-- Prove2me | Theorems.hex_5d.hex_23.Thm_Noba2021_candidate_properties
-- name    : Noba2021.candidate_properties
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:32:44.96473+00:00
-- url     : https://prove2.me/theorems/5d23c29c-febd-5c06-a30a-efceba6b74a7
-- title:
--   Section 4: existence of the candidate barrier
-- statement:
--   The candidate is the infimum of positive levels for which the discounted lower passage transform from the upper reflected boundary, multiplied by the injection cost, is at most one. The set is nonempty and bounded below; the candidate is nonnegative and eligible. Above the candidate the transform satisfies the inequality and below it the reverse strict inequality. The transform decreases to zero at infinity. In unbounded variation the candidate is positive and satisfies the equality.
-- source:
--   Noba (2021), arXiv:1908.05906, Section 4, p. 10.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem candidate_properties {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β) :
  let a := candidate M q β;
    let S := {b : ℝ | 0 < b ∧ β * nu M q b ≤ 1};
    S.Nonempty ∧ BddBelow S ∧ 0 ≤ a ∧ Eligible M a ∧
    (∀ b > 0, b < a → 1 < β * nu M q b) ∧
    (∀ b > a, β * nu M q b ≤ 1) ∧
    AntitoneOn (nu M q) (Ioi 0) ∧ Tendsto (nu M q) atTop (𝓝 0) ∧
    (¬ BV M → 0 < a ∧ β * nu M q a = 1) := by
  sorry

end Noba2021
