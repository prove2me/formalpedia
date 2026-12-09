-- Prove2me | Theorems.hex_87.hex_e1.Thm_Noba2021_lemma5_7
-- name    : Noba2021.lemma5_7
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:36:12.95925+00:00
-- url     : https://prove2.me/theorems/87e15d72-b7a3-5e72-bd45-095189510bb3
-- title:
--   Lemma 5.7: harmonicity inside the selected barrier
-- statement:
--   For the selected barrier there are representatives of the first and second densities with the regularity and slope properties above, such that the compensated generator is well defined and the discounted generator is zero throughout the open reserve interval.
-- source:
--   Noba (2021), arXiv:1908.05906, Lemma 5.7, equations (5.30)–(5.32).

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem lemma5_7 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β) :
  let a := candidate M q β;
    let w := v M q β a;
    ∃ d e : ℝ → ℝ, Cline1 w d ∧ (¬ BV M → Cline2 w d e) ∧
      (∀ x > 0, 1 ≤ d x ∧ d x ≤ β) ∧
      (∀ x ≥ a, d x = 1 ∧ e x = 0) ∧
      (∀ x ∈ Ioo 0 a, Integrable (jumpIntegrand w d x) M.ν ∧ generator M w d e x - q*w x = 0) := by
  sorry

end Noba2021
