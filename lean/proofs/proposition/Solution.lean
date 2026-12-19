import Target
import SlotSymmetry

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  fun h => BS.counterexample (h 1 le_rfl)
