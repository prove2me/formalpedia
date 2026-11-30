-- Prove2me | Theorems.hex_7f.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_HT_ProjEig_rho_mul_eigProj
-- name    : GlobalTheory.CompanionTheory.Ar.HT.ProjEig.rho_mul_eigProj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:05:54.405816+00:00
-- url     : https://prove2.me/theorems/7fbca3a2-95ad-5477-b4f3-ea56cf95e91e
-- title:
--   Proj Eig: rho mul eig Proj
-- statement:
--   The Proj Eig construction uses the rho mul eig Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RelatedPairsOrbitalTermEq.lean#L61-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RelatedPairsOrbitalTermEq.lean#L61-L81

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.ProjEig
open Module NumberField
variable {E : Type} [Field E] [NumberField E]
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem GlobalTheory.CompanionTheory.Ar.HT.ProjEig.rho_mul_eigProj (ρ : 𝓞 E →+* Module.End K V) (σ : E →+* K) (a : 𝓞 E) :
    ρ a * eigProj ρ σ = σ (a : E) • eigProj ρ σ := by sorry
