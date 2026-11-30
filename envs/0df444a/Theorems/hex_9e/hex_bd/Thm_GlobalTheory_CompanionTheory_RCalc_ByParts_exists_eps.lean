-- Prove2me | Theorems.hex_9e.hex_bd.Thm_GlobalTheory_CompanionTheory_RCalc_ByParts_exists_eps
-- name    : GlobalTheory.CompanionTheory.RCalc.ByParts.exists_eps
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:11:37.51584+00:00
-- url     : https://prove2.me/theorems/9ebdf0da-3487-57f5-bf56-93a943bcf82f
-- title:
--   By Parts: exists eps
-- statement:
--   The By Parts construction uses the exists eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousOnFderivApply.lean#L74-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousOnFderivApply.lean#L74-L78

import Mathlib
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_ef.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHoldStatement
import Definitions.hex_73.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneralLinearGroupUnimodularStatement
import Definitions.hex_ac.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnFderivApply
import Theorems.hex_3d.hex_7a.Thm_Formalism_FN_WDiv_exists_eps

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

theorem GlobalTheory.CompanionTheory.RCalc.ByParts.exists_eps (X : Mat n) : ∃ ε > 0, ∀ t ∈ Metric.closedBall (0 : ℝ) ε, c X t ∈ GLs n := by sorry
