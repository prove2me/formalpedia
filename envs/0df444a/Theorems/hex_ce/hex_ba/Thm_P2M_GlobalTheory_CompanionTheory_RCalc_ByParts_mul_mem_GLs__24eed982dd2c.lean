-- Prove2me | Theorems.hex_ce.hex_ba.Thm_P2M_GlobalTheory_CompanionTheory_RCalc_ByParts_mul_mem_GLs__24eed982dd2c
-- name    : P2M_GlobalTheory_CompanionTheory_RCalc_ByParts_mul_mem_GLs__24eed982dd2c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T17:25:48.494501+00:00
-- url     : https://prove2.me/theorems/cebaf847-8353-5198-a599-9e9dc17abe8c
-- title:
--   P2 M Global Theory Companion Theory RCalc By Parts mul mem GLs  24eed982dd2c: P2 M Global Theory Companion Theory RCalc By Parts mul mem GLs  24eed982dd2c
-- statement:
--   The P2 M Global Theory Companion Theory RCalc By Parts mul mem GLs  24eed982dd2c construction uses the P2 M Global Theory Companion Theory RCalc By Parts mul mem GLs  24eed982dd2c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousOnFderivApply.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousOnFderivApply.lean#L83-L85

import Mathlib
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_ef.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHoldStatement
import Definitions.hex_73.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneralLinearGroupUnimodularStatement
import Definitions.hex_ac.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnFderivApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RCalc GlobalTheory.CompanionTheory.RCalc.ByParts
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_RCalc_ByParts_mul_mem_GLs__24eed982dd2c {x y : Mat n} (hx : x ∈ GLs n) (hy : y ∈ GLs n) : x * y ∈ GLs n := by sorry

alias «GlobalTheory».«CompanionTheory».«RCalc».«ByParts».«mul_mem_GLs'» := P2M_GlobalTheory_CompanionTheory_RCalc_ByParts_mul_mem_GLs__24eed982dd2c
