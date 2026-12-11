-- Prove2me | Theorems.hex_5d.hex_b6.Thm_Mata2024_lemma3_4
-- name    : Mata2024.lemma3_4
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:20:04.473856+00:00
-- url     : https://prove2.me/theorems/5db6e32b-7187-5590-b14e-ba043c832200
-- title:
--   Lemma 3.4: interpolation at positive candidate
-- statement:
--   For a positive candidate some interpolation parameter in the unit interval makes the mixed strict/weak lower passage criterion with its corresponding mixed payoff slope equal one.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Lemma 3.4 and Appendix A.3.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem lemma3_4 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (hreg : ResolventRegular M) (hb : 0 < candidate M (q+r) r β w) :
  ∃ p ∈ Icc (0 : ℝ) 1, mixedG M (q+r) r β (candidate M (q+r) r β w) p w (candidate M (q+r) r β w) = 1 := by
  sorry

end Mata2024
