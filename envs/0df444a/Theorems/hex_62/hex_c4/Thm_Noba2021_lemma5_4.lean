-- Prove2me | Theorems.hex_62.hex_c4.Thm_Noba2021_lemma5_4
-- name    : Noba2021.lemma5_4
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:34:34.531952+00:00
-- url     : https://prove2.me/theorems/62c415b2-b740-546a-87ec-5b2184f654f9
-- title:
--   Lemma 5.4: continuity and affine extensions
-- statement:
--   Every eligible barrier value is continuous on the real line. Above the barrier it is the boundary value plus the excess reserve; below zero it is the value at zero plus the injection cost multiplied by the initial reserve.
-- source:
--   Noba (2021), arXiv:1908.05906, Lemma 5.4, equation (5.15).

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem lemma5_4 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (β a : ℝ) (ha : Eligible M a) :
  Continuous (v M q β a) ∧
    (∀ x ≥ a, v M q β a x = v M q β a a + x-a) ∧
    (∀ x ≤ 0, v M q β a x = v M q β a 0 + β*x) := by
  sorry

end Noba2021
