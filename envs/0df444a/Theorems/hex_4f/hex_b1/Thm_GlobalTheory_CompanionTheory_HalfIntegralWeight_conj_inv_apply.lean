-- Prove2me | Theorems.hex_4f.hex_b1.Thm_GlobalTheory_CompanionTheory_HalfIntegralWeight_conj_inv_apply
-- name    : GlobalTheory.CompanionTheory.HalfIntegralWeight.conj_inv_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:31.906323+00:00
-- url     : https://prove2.me/theorems/4fb16e1d-0b2e-5b1a-ae70-2632c39c62c2
-- title:
--   Half Integral Weight: conj inv apply
-- statement:
--   The Half Integral Weight construction uses the conj inv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingOfBound.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingOfBound.lean#L78-L81

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_07.hex_f0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailBis
import Definitions.hex_1a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingOfBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open MeasureTheory Complex Filter Topology
open scoped ComplexConjugate Real
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntegralWeight

theorem GlobalTheory.CompanionTheory.HalfIntegralWeight.conj_inv_apply {M : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M) (u : ZMod M) :
    conj (ψ⁻¹ u) = ψ u := by sorry
