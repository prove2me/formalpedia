-- Prove2me | Theorems.hex_bf.hex_a5.Thm_GlobalTheory_T_hasTopFormChartIntegral_zero
-- name    : GlobalTheory.T.hasTopFormChartIntegral_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:07:29.764403+00:00
-- url     : https://prove2.me/theorems/bfa53f26-6d9a-59e3-89c3-f2b3a200451d
-- title:
--   T: has Top Form Chart Integral zero
-- statement:
--   The T construction uses the has Top Form Chart Integral zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasTopFormChartIntegralZeroStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasTopFormChartIntegralZeroStatement.lean#L8-L9

import Mathlib
import Definitions.hex_88.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTopFormChartIntegralZero
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_09.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTopFormChartIntegralZeroStatement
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

theorem GlobalTheory.T.hasTopFormChartIntegral_zero : ∀ {n : ℕ} {Y κ : Type} [TopologicalSpace Y] [MeasurableSpace Y] (e : κ → OpenPartialHomeomorph Y (V n)) (S : Set Y), HasInt e (fun _ _ => 0) S 0 := by sorry
