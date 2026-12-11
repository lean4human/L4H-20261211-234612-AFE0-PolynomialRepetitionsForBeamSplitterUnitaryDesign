import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ k : ℕ, 1 ≤ k →
    let X := fun n : ℕ => {s : Finset (Fin n) // s.card = k}
    let Gate := fun n : ℕ => (Fin n × Fin n) × Bool
    let Quad := fun n : ℕ => X n × X n × X n × X n
    let swap := fun (n : ℕ) (g : Gate n) (s : X n) =>
      s.val.map (Equiv.swap g.1.1 g.1.2).toEmbedding
    let gateEntry : ∀ n, Gate n → ℝ → X n → X n → ℝ :=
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
    let gateMoment : ∀ n, Gate n → Matrix (Quad n) (Quad n) ℂ :=
      fun n g row col =>
        let sample := fun j : Fin 8 =>
          let θ := 2 * Real.pi * ((j.val : ℕ) : ℝ) / 8
          ((gateEntry n g θ row.1 col.1 * gateEntry n g θ row.2.1 col.2.1 *
            gateEntry n g θ row.2.2.1 col.2.2.1 * gateEntry n g θ row.2.2.2 col.2.2.2 : ℝ) : ℂ)
        Finset.univ.sum sample / 8
    let circuitMoment : ∀ n, List (Gate n) → ℕ → Matrix (Quad n) (Quad n) ℂ :=
      fun n gates repetitions => (gates.reverse.map (gateMoment n)).prod ^ repetitions
    let pairVector : ∀ n, Quad n → ℂ := fun _ row =>
      if row.1 = row.2.2.1 ∧ row.2.1 = row.2.2.2 then 1 else 0
    let crossVector : ∀ n, Quad n → ℂ := fun _ row =>
      if row.1 = row.2.2.2 ∧ row.2.1 = row.2.2.1 then 1 else 0
    let haarMoment : ∀ n, Matrix (Quad n) (Quad n) ℂ :=
      fun n row col =>
        let d : ℂ := (Fintype.card (X n) : ℕ)
        let p := pairVector n
        let q := crossVector n
        (d * (p row * p col + q row * q col) - (p row * q col + q row * p col)) /
          (d * (d ^ 2 - 1))
    let connected : ∀ n, List (Gate n) → Prop :=
      fun n gates =>
        (∀ g ∈ gates, g.1.1 ≠ g.1.2) ∧
          (SimpleGraph.fromRel (fun a b : Fin n =>
            ∃ g ∈ gates, g.1.1 = a ∧ g.1.2 = b)).Connected
    let polynomial : (ℕ → ℕ) → Prop := fun f =>
      ∃ c a N : ℕ, 0 < c ∧ ∀ n, N ≤ n → 2 ≤ n → f n ≤ c * n ^ a
    let positive : (ℕ → ℕ) → Prop := fun L => ∀ n, 2 ≤ n → 1 ≤ L n
    ∀ gates : (n : ℕ) → List (Gate n),
      (∀ n, 2 ≤ n → connected n (gates n)) →
      polynomial (fun n => (gates n).length) →
      let exponentiallySmall : (ℕ → ℕ) → Prop := fun L =>
        ∃ (C α : ℝ) (N : ℕ), 0 < C ∧ 0 < α ∧ ∀ n, N ≤ n → 2 ≤ n → k < n →
          ∀ v : Quad n → ℂ,
            let A := haarMoment n - circuitMoment n (gates n) (L n)
            Finset.univ.sum (fun i => ‖A.mulVec v i‖ ^ 2) ≤
              (C * Real.exp (-α * (n : ℝ))) ^ 2 * Finset.univ.sum (fun i => ‖v i‖ ^ 2)
      ∃ L, positive L ∧ polynomial L ∧ exponentiallySmall L
