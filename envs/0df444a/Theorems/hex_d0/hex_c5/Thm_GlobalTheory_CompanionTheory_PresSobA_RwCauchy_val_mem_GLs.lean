-- Prove2me | Theorems.hex_d0.hex_c5.Thm_GlobalTheory_CompanionTheory_PresSobA_RwCauchy_val_mem_GLs
-- name    : GlobalTheory.CompanionTheory.PresSobA.RwCauchy.val_mem_GLs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:17:21.068941+00:00
-- url     : https://prove2.me/theorems/d0c5a887-9f64-53ea-98f0-cccef97bdfcc
-- title:
--   Rw Cauchy: val mem GLs
-- statement:
--   The Rw Cauchy construction uses the val mem GLs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SobolevSequenceUniformCauchy.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SobolevSequenceUniformCauchy.lean#L15-L16

import Mathlib
import Definitions.hex_4b.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevPointwiseBound
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
import Definitions.hex_b6.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartAndRightWordsSmooth
import Definitions.hex_1e.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevSequenceUniformCauchy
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresSobA GlobalTheory.CompanionTheory.PresSobA.RwCauchy

theorem GlobalTheory.CompanionTheory.PresSobA.RwCauchy.val_mem_GLs {n : ℕ} (y : G n) : y.val ∈ GLs n := by sorry
