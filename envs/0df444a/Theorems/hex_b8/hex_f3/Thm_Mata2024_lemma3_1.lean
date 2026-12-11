-- Prove2me | Theorems.hex_b8.hex_f3.Thm_Mata2024_lemma3_1
-- name    : Mata2024.lemma3_1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:19:06.433985+00:00
-- url     : https://prove2.me/theorems/b8f35982-4fd7-52af-ab51-f761645dd1a0
-- title:
--   Lemma 3.1: resolvent density under one-sided finite activity
-- statement:
--   If jump activity is finite on at least one side, the killed upper-reflected resolvent in unbounded variation has the locally bounded, almost everywhere continuous density of Assumption 3.1.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Lemma 3.1 and Appendix A.2.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem lemma3_1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (hf : M.ν (Ioi 0) < ⊤ ∨ M.ν (Iio 0) < ⊤) :
  ResolventRegular M := by
  sorry

end Mata2024
