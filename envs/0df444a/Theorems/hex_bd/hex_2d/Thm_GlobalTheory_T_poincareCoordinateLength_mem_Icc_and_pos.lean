-- Prove2me | Theorems.hex_bd.hex_2d.Thm_GlobalTheory_T_poincareCoordinateLength_mem_Icc_and_pos
-- name    : GlobalTheory.T.poincareCoordinateLength_mem_Icc_and_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:45:26.555482+00:00
-- url     : https://prove2.me/theorems/bd2dd5d3-dbd6-561d-b76c-c11595d3081f
-- title:
--   T: poincare Coordinate Length mem Icc and pos
-- statement:
--   The T construction uses the poincare Coordinate Length mem Icc and pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareCoordinateLengthMemIccAndPosStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareCoordinateLengthMemIccAndPosStatement.lean#L8-L9

import Mathlib
import Definitions.hex_12.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareCoordinateLengthMemIccAndPos
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_de.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareCoordinateLengthMemIccAndPosStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.poincareCoordinateLength_mem_Icc_and_pos : ∀ {n : ℕ} (S : Finset (Fin n)) (v : V n), (∀ a ∈ S, ‖v a‖ ≤ 1 / 2) → (∀ a, 0 ≤ poinWt S v a ∧ poinWt S v a ≤ 1) ∧ ((∀ a ∈ S, v a ≠ 0) → ∀ a, 0 < poinWt S v a) := by sorry
