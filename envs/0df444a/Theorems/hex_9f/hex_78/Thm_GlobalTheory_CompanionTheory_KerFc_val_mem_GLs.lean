-- Prove2me | Theorems.hex_9f.hex_78.Thm_GlobalTheory_CompanionTheory_KerFc_val_mem_GLs
-- name    : GlobalTheory.CompanionTheory.KerFc.val_mem_GLs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:21:39.579116+00:00
-- url     : https://prove2.me/theorems/9f78cb90-0e3b-5f69-a04b-1e570065fb64
-- title:
--   Ker Fc: val mem GLs
-- statement:
--   The Ker Fc construction uses the val mem GLs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveIntegralIdentity.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveIntegralIdentity.lean#L23-L25

import Mathlib
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_27.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveIntegralIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerFc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.CompanionTheory.KerFc.val_mem_GLs {n : ℕ} (y : G n) : y.val ∈ GLs n := by sorry
