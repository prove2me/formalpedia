-- Prove2me | Theorems.hex_59.hex_92.Thm_GlobalTheory_CompanionTheory_PresSobA_MolDiff_continuous_rmul
-- name    : GlobalTheory.CompanionTheory.PresSobA.MolDiff.continuous_rmul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:09:07.585327+00:00
-- url     : https://prove2.me/theorems/59927197-0398-5eb3-b6f0-7621a198da3d
-- title:
--   Mol Diff: continuous rmul
-- statement:
--   The Mol Diff construction uses the continuous rmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MollificationDifferentiable.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MollificationDifferentiable.lean#L28-L29

import Mathlib
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
import Definitions.hex_02.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationDifferentiable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.PresSobA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresSobA GlobalTheory.CompanionTheory.PresSobA.MolDiff
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.PresSobA.MolDiff.continuous_rmul : Continuous (rmul : Mat n → CLof (Mat n) (Mat n)) := by sorry
