-- Prove2me | Theorems.hex_a1.hex_a7.Thm_GlobalTheory_CompanionTheory_KerFc_sr_val_mem
-- name    : GlobalTheory.CompanionTheory.KerFc.sr_val_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:13:22.860212+00:00
-- url     : https://prove2.me/theorems/a1a76dfa-db4f-4c89-b7c7-9f4a9744fa81
-- title:
--   Ker Fc: sr val mem
-- statement:
--   The Ker Fc construction uses the sr val mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelRowSupport.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelRowSupport.lean#L45-L47

import Mathlib
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_b6.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRowSupport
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

theorem GlobalTheory.CompanionTheory.KerFc.sr_val_mem {n : ℕ} (y : G n) : y.val ∈ GLs n := by sorry
