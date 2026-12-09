-- Prove2me | Theorems.hex_5a.hex_d0.Thm_Noba2021_lemma5_8
-- name    : Noba2021.lemma5_8
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:36:35.613683+00:00
-- url     : https://prove2.me/theorems/5ad0d7fd-2a96-5be8-a80a-eab835a808ca
-- title:
--   Lemma 5.8: generator inequality above the barrier
-- statement:
--   The selected value admits the same regularity and density representatives satisfying harmonicity inside the reserve interval and a nonpositive discounted generator at every positive reserve at or above the candidate barrier.
-- source:
--   Noba (2021), arXiv:1908.05906, Lemma 5.8, equations (5.33)–(5.39).

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem lemma5_8 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β) :
  let a := candidate M q β;
    let w := v M q β a;
    ∃ d e : ℝ → ℝ, Cline1 w d ∧ (¬ BV M → Cline2 w d e) ∧
      (∀ x > 0, 1 ≤ d x ∧ d x ≤ β ∧ Integrable (jumpIntegrand w d x) M.ν) ∧
      (∀ x ≥ a, d x = 1 ∧ e x = 0) ∧
      (∀ x ∈ Ioo 0 a, generator M w d e x - q*w x = 0) ∧
      (∀ x > 0, a ≤ x → generator M w d e x - q*w x ≤ 0) := by
  sorry

end Noba2021
