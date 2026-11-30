-- Prove2me | Theorems.hex_a0.hex_50.Thm_GlobalTheory_CompanionTheory_PresRho_mem_span_isAdW_of_kills
-- name    : GlobalTheory.CompanionTheory.PresRho.mem_span_isAdW_of_kills
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:06:48.751887+00:00
-- url     : https://prove2.me/theorems/a050dade-87cc-5e85-ab27-df999fb47f49
-- title:
--   Pres Rho: mem span is Ad W of kills
-- statement:
--   The Pres Rho construction uses the mem span is Ad W of kills property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AnnihilatorSpannedByWeightVectors.lean#L33-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AnnihilatorSpannedByWeightVectors.lean#L33-L58

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_b4.hex_0d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_EigenvectorsSumZeroEqZero
import Definitions.hex_39.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnihilatorSpannedByWeightVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic.HarishChandra GlobalTheory.CompanionTheory.PresRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho

theorem GlobalTheory.CompanionTheory.PresRho.mem_span_isAdW_of_kills {n : ℕ} {A : Type} [AddCommGroup A] [Module ℂ A]
    (φ : U n →ₐ[ℂ] Module.End ℂ A) (t : A) (hd : ∀ k, φ (e (k, k)) t = rhoVec n k • t)
    (x : U n) (hx : φ x t = 0) :
    x ∈ Submodule.span ℂ {y : U n | ∃ μ : Fin n → ℤ, IsAdW μ y ∧ φ y t = 0} := by sorry
