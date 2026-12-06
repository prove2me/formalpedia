-- Prove2me | Theorems.hex_b3.hex_ad.Thm_GlobalTheory_GoodTop_contDiff_logCutoff
-- name    : GlobalTheory.GoodTop.contDiff_logCutoff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T18:55:05.032584+00:00
-- url     : https://prove2.me/theorems/b3ad0311-a728-53ca-899c-3d53a25726d5
-- title:
--   Good Top: cont Diff log Cutoff
-- statement:
--   The Good Top construction uses the cont Diff log Cutoff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLogCutoffBoundedPoincareGradient.lean#L32-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLogCutoffBoundedPoincareGradient.lean#L32-L49

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_b5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogCutoffBoundedPoincareGradient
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
open MeasureTheory Filter Topology
open scoped ContDiff Matrix
set_option autoImplicit false

theorem GlobalTheory.GoodTop.contDiff_logCutoff (k : ℕ) : ContDiff ℝ ∞ (_root_.GlobalTheory.GoodTop.logCutoff k) := by sorry
