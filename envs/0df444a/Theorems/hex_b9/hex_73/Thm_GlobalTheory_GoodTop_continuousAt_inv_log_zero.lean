-- Prove2me | Theorems.hex_b9.hex_73.Thm_GlobalTheory_GoodTop_continuousAt_inv_log_zero
-- name    : GlobalTheory.GoodTop.continuousAt_inv_log_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T18:55:04.153385+00:00
-- url     : https://prove2.me/theorems/b973a804-ea8b-516c-950c-d1254f828a3c
-- title:
--   Good Top: continuous At inv log zero
-- statement:
--   The Good Top construction uses the continuous At inv log zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOnInvMulLogSqNearZero.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOnInvMulLogSqNearZero.lean#L8-L16

import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_c7.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnInvMulLogSqNearZero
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
open GlobalTheory GlobalTheory.GoodTop

theorem GlobalTheory.GoodTop.continuousAt_inv_log_zero : ContinuousAt (fun t : ℝ => (Real.log t)⁻¹) 0 := by sorry
