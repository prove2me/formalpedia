-- Prove2me | Theorems.hex_b5.hex_62.Thm_Noba2021_lemma4_3
-- name    : Noba2021.lemma4_3
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:33:20.879281+00:00
-- url     : https://prove2.me/theorems/b56233a9-020a-5534-be71-d56d15194a19
-- title:
--   Lemma 4.3: zero-barrier limit
-- statement:
--   In bounded variation, expected discounted dividends and expected discounted injections converge to their zero-barrier values as positive barriers decrease to zero. Consequently the net value converges for every injection cost.
-- source:
--   Noba (2021), arXiv:1908.05906, Lemma 4.3, p. 12.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem lemma4_3 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (x : ℝ) (hbv : BV M) :
  Tendsto (VL M q x) (𝓝[>] 0) (𝓝 (VL M q x 0)) ∧
    Tendsto (VR M q x) (𝓝[>] 0) (𝓝 (VR M q x 0)) := by
  sorry

end Noba2021
