-- Prove2me | Theorems.hex_a9.hex_0b.Thm_Mata2024_payoff_slopes
-- name    : Mata2024.payoff_slopes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:08:33.165574+00:00
-- url     : https://prove2.me/theorems/a90b3728-137b-59f7-a770-44993cf02a32
-- title:
--   Remark 2.3: payoff slope bounds
-- statement:
--   The right derivative of the concave payoff decreases. The auxiliary function equal to injection cost times total discount less termination intensity times that derivative is increasing, nonnegative and bounded above by injection cost times total discount. Its limit exceeds $(\beta-1)(q+r)$.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Remark 2.3.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem payoff_slopes {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) :
  let l := fun y => β*(q+r)-r*rightSlope w y;
    AntitoneOn (rightSlope w) (Ici 0) ∧ MonotoneOn l (Ici 0) ∧
    (∀ y ≥ 0, 0 ≤ l y ∧ l y ≤ β*(q+r)) ∧
    ∃ a : ℝ, (β-1)*(q+r) < a ∧ Tendsto l atTop (𝓝 a) := by
  sorry

end Mata2024
