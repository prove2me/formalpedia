-- Prove2me | Theorems.hex_cd.hex_84.Thm_Noba2021_lemma3_3
-- name    : Noba2021.lemma3_3
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:32:11.004478+00:00
-- url     : https://prove2.me/theorems/cd843bf4-f1f1-56e4-b6a4-747e82414cfe
-- title:
--   Lemma 3.3: zero-barrier finite values
-- statement:
--   For bounded-variation paths, both expected discounted regulators of the zero-barrier policy are finite for every real initial reserve, and the policy is admissible.
-- source:
--   Noba (2021), arXiv:1908.05906, Lemma 3.3, p. 9.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem lemma3_3 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (x : ℝ) (hbv : BV M) :
  Admissible M q x (barrier M 0 x) ∧ dividendNPV P q (barrier M 0 x) < ⊤ ∧ injectionNPV P q (barrier M 0 x) < ⊤ := by
  sorry

end Noba2021
