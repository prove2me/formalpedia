-- Prove2me | Theorems.hex_83.hex_a3.Thm_GlobalTheory_CompanionTheory_KerFc_isSec_lTr
-- name    : GlobalTheory.CompanionTheory.KerFc.isSec_lTr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:02:01.639683+00:00
-- url     : https://prove2.me/theorems/83a342cc-8fce-5c10-911c-1c46d29b4a62
-- title:
--   Ker Fc: is Sec l Tr
-- statement:
--   The Ker Fc construction uses the is Sec l Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelRowLeftInvariant.lean#L47-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelRowLeftInvariant.lean#L47-L53

import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_cc.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRowLeftInvariant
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

theorem GlobalTheory.CompanionTheory.KerFc.isSec_lTr {n : ℕ} {E : KMod n} (x : G n) {f : Mat n → E.V} (hf : IsSec E f) : IsSec E (lTr x f) := by sorry
