-- Prove2me | Theorems.hex_68.hex_75.Thm_GlobalTheory_T_integrableOn_inv_mul_log_sq_near_zero
-- name    : GlobalTheory.T.integrableOn_inv_mul_log_sq_near_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:07:26.117389+00:00
-- url     : https://prove2.me/theorems/6875ca8c-804b-52b7-aad3-740c86455931
-- title:
--   T: integrable On inv mul log sq near zero
-- statement:
--   The T construction uses the integrable On inv mul log sq near zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOnInvMulLogSqNearZeroStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOnInvMulLogSqNearZeroStatement.lean#L8-L9

import Mathlib
import Definitions.hex_c7.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnInvMulLogSqNearZero
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_12.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnInvMulLogSqNearZeroStatement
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

theorem GlobalTheory.T.integrableOn_inv_mul_log_sq_near_zero : IntegrableOn (fun t : ℝ => t * (t * |Real.log t|)⁻¹ ^ 2) (Set.Ioc 0 (1 / 2)) := by sorry
