-- Prove2me | Theorems.hex_d2.hex_f9.Thm_GlobalTheory_CompanionTheory_KerFc_actFormula
-- name    : GlobalTheory.CompanionTheory.KerFc.actFormula
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:01:46.149204+00:00
-- url     : https://prove2.me/theorems/d2f9c5ac-8e42-5916-97eb-85f7d6a3f452
-- title:
--   Ker Fc: act Formula
-- statement:
--   The Ker Fc construction uses the act Formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelActionFormula.lean#L49-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelActionFormula.lean#L49-L93

import Mathlib
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_32.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelActionFormula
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

theorem GlobalTheory.CompanionTheory.KerFc.actFormula (hLt : LtSob) (hComm : LtComm) : ActFormula := by sorry
