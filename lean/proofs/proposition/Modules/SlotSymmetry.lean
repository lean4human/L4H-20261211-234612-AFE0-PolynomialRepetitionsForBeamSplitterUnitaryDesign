import Target

/- Adapted from ElonSG's EC25 proof under CC BY 4.0.
https://github.com/lean4human/L4H-20261211-234511-EC25-BeamSplitterUnitaryDesignAtVarianceScale/blob/949e0fc45517f6e88da7d8df2ca98ca3c4c13929/lean/proofs/proposition/Modules/SlotSymmetry.lean
https://creativecommons.org/licenses/by/4.0/
This version removes the variance estimates and rules out every candidate sequence
in the existence question before (F.93) of Monbroussou et al., arXiv:2309.15547v4. -/
noncomputable section
open Matrix
namespace BS
variable {n : ℕ}

/- Name the local definitions of the frozen question in the weight-one sector. -/
abbrev X := fun n : ℕ => {s : Finset (Fin n) // s.card = 1}

abbrev Gate := fun n : ℕ => (Fin n × Fin n) × Bool

abbrev Quad := fun n : ℕ => X n × X n × X n × X n

def swap := fun (n : ℕ) (g : Gate n) (s : X n) =>
      s.val.map (Equiv.swap g.1.1 g.1.2).toEmbedding

def gateEntry : ∀ n, Gate n → ℝ → X n → X n → ℝ :=
      fun n g θ row col =>
        let lo := min g.1.1 g.1.2
        let hi := max g.1.1 g.1.2
        let flipped := swap n g col
        if flipped = col.val then
          if row = col then 1 else 0
        else if row = col then Real.cos θ
        else if row.val = flipped then
          let between := (col.val.filter fun i => lo < i ∧ i < hi).card
          let sign : ℝ := if g.2 = true then (-1 : ℝ) ^ between else 1
          if lo ∈ col.val then sign * Real.sin θ else -sign * Real.sin θ
        else 0

def gateMoment : ∀ n, Gate n → Matrix (Quad n) (Quad n) ℂ :=
      fun n g row col =>
        let sample := fun j : Fin 8 =>
          let θ := 2 * Real.pi * ((j.val : ℕ) : ℝ) / 8
          ((gateEntry n g θ row.1 col.1 * gateEntry n g θ row.2.1 col.2.1 *
            gateEntry n g θ row.2.2.1 col.2.2.1 * gateEntry n g θ row.2.2.2 col.2.2.2 : ℝ) : ℂ)
        Finset.univ.sum sample / 8

def circuitMoment : ∀ n, List (Gate n) → ℕ → Matrix (Quad n) (Quad n) ℂ :=
      fun n gates repetitions => (gates.reverse.map (gateMoment n)).prod ^ repetitions

def pairVector : ∀ n, Quad n → ℂ := fun _ row =>
      if row.1 = row.2.2.1 ∧ row.2.1 = row.2.2.2 then 1 else 0

def crossVector : ∀ n, Quad n → ℂ := fun _ row =>
      if row.1 = row.2.2.2 ∧ row.2.1 = row.2.2.1 then 1 else 0

def haarMoment : ∀ n, Matrix (Quad n) (Quad n) ℂ :=
      fun n row col =>
        let d : ℂ := (Fintype.card (X n) : ℕ)
        let p := pairVector n
        let q := crossVector n
        (d * (p row * p col + q row * q col) - (p row * q col + q row * p col)) /
          (d * (d ^ 2 - 1))

def connected : ∀ n, List (Gate n) → Prop :=
      fun n gates =>
        (∀ g ∈ gates, g.1.1 ≠ g.1.2) ∧
          (SimpleGraph.fromRel (fun a b : Fin n =>
            ∃ g ∈ gates, g.1.1 = a ∧ g.1.2 = b)).Connected

def polynomial : (ℕ → ℕ) → Prop := fun f =>
      ∃ c a N : ℕ, 0 < c ∧ ∀ n, N ≤ n → 2 ≤ n → f n ≤ c * n ^ a

def positive : (ℕ → ℕ) → Prop := fun L => ∀ n, 2 ≤ n → 1 ≤ L n

def small (gates : (n : ℕ) → List (Gate n)) (L : ℕ → ℕ) :=
  ∃ (C α : ℝ) (N : ℕ), 0 < C ∧ 0 < α ∧ ∀ n, N ≤ n → 2 ≤ n → 1 < n →
    ∀ v : Quad n → ℂ,
      let A := haarMoment n - circuitMoment n (gates n) (L n)
      Finset.univ.sum (fun i => ‖A.mulVec v i‖ ^ 2) ≤
        (C * Real.exp (-α * (n : ℝ))) ^ 2 * Finset.univ.sum (fun i => ‖v i‖ ^ 2)

def claim :=
  ∀ gates : (n : ℕ) → List (Gate n),
    (∀ n, 2 ≤ n → connected n (gates n)) →
    polynomial (fun n => (gates n).length) →
    ∃ L, positive L ∧ polynomial L ∧ small gates L

def single (a : Fin n) : X n := ⟨{a}, by simp⟩

lemma singleton (x : X n) : ∃ a, x = single a := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp x.property
  exact ⟨a, Subtype.ext ha⟩

theorem dimension (n : ℕ) : Fintype.card (X n) = n := by
  refine (Fintype.card_congr (Equiv.ofBijective (@single n) ⟨?_, ?_⟩)).symm.trans (Fintype.card_fin n)
  · intro i j h
    exact Finset.singleton_injective (congrArg Subtype.val h)
  · intro x
    obtain ⟨a,rfl⟩ := singleton x
    exact ⟨a,rfl⟩

/- Use a connected family of polynomial length containing every ordered distinct pair. -/
def pattern (n : ℕ) : List (Gate n) :=
  (Finset.univ.filter (fun g : Gate n => g.1.1 ≠ g.1.2 ∧ g.2 = false)).toList

lemma edge {a b : Fin n} (h : a ≠ b) : ((a,b),false) ∈ pattern n := by
  simp [pattern,h]

theorem joined (n : ℕ) (hn : 2 ≤ n) : connected n (pattern n) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  constructor
  · intro g hg
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hg)).2.1
  constructor
  intro a b
  by_cases he : a = b
  · subst b
    exact SimpleGraph.Reachable.rfl
  apply SimpleGraph.Adj.reachable
  rw [SimpleGraph.fromRel_adj]
  exact ⟨he,Or.inl ⟨((a,b),false),edge he,rfl,rfl⟩⟩

theorem length_bound (n : ℕ) : (pattern n).length ≤ 2 * n ^ 2 := by
  rw [pattern,Finset.length_toList]
  apply (Finset.card_filter_le _ _).trans
  simp [Gate,pow_two,mul_comm]

/- All four slots of a real gate sample are identical factors. The complex Haar moment distinguishes the middle slots. -/
def exchange : Equiv.Perm (Quad n) where
  toFun x := (x.1,x.2.2.1,x.2.1,x.2.2.2)
  invFun x := (x.1,x.2.2.1,x.2.1,x.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def symmetric (A : Matrix (Quad n) (Quad n) ℂ) :=
  ∀ i j, A (exchange i) (exchange j) = A i j

lemma sym_gate (g : Gate n) : symmetric (gateMoment n g) := by
  intro i j
  simp only [gateMoment]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [exchange, Equiv.coe_fn_mk]
  rw [mul_right_comm _ (gateEntry n g _ i.2.2.1 j.2.2.1) (gateEntry n g _ i.2.1 j.2.1)]

lemma sym_one : symmetric (n:=n) 1 := by
  intro i j
  simp [one_apply]

lemma sym_mul {A B : Matrix (Quad n) (Quad n) ℂ} (ha : symmetric A) (hb : symmetric B) :
    symmetric (A * B) := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp exchange]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg₂ (· * ·) (ha i k) (hb k j)

lemma sym_list (gs : List (Gate n)) : symmetric (gs.map (gateMoment n)).prod := by
  induction gs with
  | nil => exact sym_one
  | cons g l ih => exact sym_mul (sym_gate g) ih

theorem sym_circuit (gs : List (Gate n)) (l : ℕ) : symmetric (circuitMoment n gs l) := by
  unfold circuitMoment
  induction l with
  | zero => rw [pow_zero]; exact sym_one
  | succ l ih => rw [pow_succ]; exact sym_mul ih (sym_list _)

def index (a b : X n) : Quad n := (a,b,a,b)

lemma haar_zero {a b : X n} (h : a ≠ b) :
    haarMoment n (exchange (index a b)) (exchange (index a b)) = 0 := by
  simp [haarMoment,exchange,index,pairVector,crossVector,h]

lemma haar_val {a b : X n} (h : a ≠ b) (hn : 2 ≤ n) :
    ‖haarMoment n (index a b) (index a b)‖ * ((n:ℝ)^2 - 1) = 1 := by
  have ht : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hsq : 0 < (n:ℝ)^2 - 1 := by nlinarith
  have hnz : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have he : haarMoment n (index a b) (index a b) = 1 / ((n:ℂ)^2 - 1) := by
    simp [haarMoment,index,pairVector,crossVector,h]
    rw [← one_div,← mul_div_mul_left (1:ℂ) _ hnz,mul_one]
  rw [he,norm_div,norm_one,← Complex.ofReal_natCast,← Complex.ofReal_pow,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hsq,div_mul_cancel₀ _ hsq.ne']

/- Test two diagonal entries on unit coordinate vectors, then compare polynomial and exponential decay. -/
def close (A : Matrix (Quad n) (Quad n) ℂ) (r : ℝ) :=
  ∀ v : Quad n → ℂ, ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ r ^ 2 * ∑ i, ‖v i‖ ^ 2

lemma diagonal {A : Matrix (Quad n) (Quad n) ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : close A r) (i : Quad n) : ‖A i i‖ ≤ r := by
  let v : Quad n → ℂ := Pi.single i 1
  have hu : ∑ j, ‖v j‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [v]
    · intro j _ hj
      simp [v,Pi.single_eq_of_ne hj]
    · simp
  have ht : ‖(A *ᵥ v) i‖^2 ≤ ∑ j, ‖(A *ᵥ v) j‖^2 :=
    Finset.single_le_sum (f := fun j => ‖(A *ᵥ v) j‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hh := ht.trans (h v)
  rw [hu,mul_one] at hh
  simpa [v,mulVec_single] using le_of_sq_le_sq hh hr

theorem lower (hn : 2 ≤ n) {A : Matrix (Quad n) (Quad n) ℂ} (ha : symmetric A)
    {r : ℝ} (hr : 0 ≤ r) (he : close (haarMoment n - A) r) :
    1 ≤ 2 * r * (n:ℝ)^2 := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have h : single a ≠ single b := by
    intro e
    have e' : a = b := Finset.singleton_injective (congrArg Subtype.val e)
    exact Nat.zero_ne_one (congrArg Fin.val e')
  let i := index (single a) (single b)
  have h1 := diagonal hr he i
  have h2 := diagonal hr he (exchange i)
  rw [Matrix.sub_apply] at h1
  rw [Matrix.sub_apply,haar_zero h,ha i i,zero_sub,norm_neg] at h2
  have h3 : ‖haarMoment n i i‖ ≤ 2*r := by
    linarith only [h1,h2,norm_sub_norm_le (haarMoment n i i) (A i i)]
  have ht : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
  calc
    1 = ‖haarMoment n i i‖ * ((n:ℝ)^2 - 1) := (haar_val h hn).symm
    _ ≤ 2*r * ((n:ℝ)^2-1) := mul_le_mul_of_nonneg_right h3 (by nlinarith)
    _ ≤ _ := by linarith

open Filter Topology

theorem impossible (gs : (n : ℕ) → List (Gate n)) (L : ℕ → ℕ) : ¬ small gs L := by
  rintro ⟨C,α,N,hc,ha,h⟩
  have hlim : Tendsto (fun n : ℕ => (α*(n:ℝ))^2 * Real.exp (-(α*(n:ℝ)))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  have ht := (hlim.const_mul (2*C)).eventually (gt_mem_nhds (show 2*C*0 < α^2 by
    rw [mul_zero]; positivity))
  obtain ⟨n,hN,hn,he⟩ := ((eventually_ge_atTop N).and ((eventually_ge_atTop 2).and ht)).exists
  change 2*C*((α*(n:ℝ))^2 * Real.exp (-(α*(n:ℝ)))) < α^2 at he
  have hl := lower hn (sym_circuit (gs n) (L n)) (r := C * Real.exp (-α*(n:ℝ)))
    (by positivity) (h n hN hn hn)
  rw [neg_mul] at hl
  linarith only [he,mul_le_mul_of_nonneg_left hl (sq_nonneg α)]

theorem counterexample : ¬ claim := by
  intro h
  obtain ⟨L, _, _, he⟩ := h pattern joined ⟨2, 2, 0, by decide, fun n _ _ => length_bound n⟩
  exact impossible pattern L he

end BS
