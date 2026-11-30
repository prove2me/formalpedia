-- Prove2me | Theorems.hex_91.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_HT_ProjEig_mem_eigSp_iff_apply
-- name    : GlobalTheory.CompanionTheory.Ar.HT.ProjEig.mem_eigSp_iff_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:06:04.560801+00:00
-- url     : https://prove2.me/theorems/912682f9-a609-4061-9a40-5f393246920a
-- title:
--   Proj Eig: mem eig Sp iff apply
-- statement:
--   The Proj Eig construction uses the mem eig Sp iff apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RelatedPairsOrbitalTermEq.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RelatedPairsOrbitalTermEq.lean#L57-L59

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

theorem GlobalTheory.CompanionTheory.Ar.HT.ProjEig.mem_eigSp_iff_apply (ρ : 𝓞 E →+* Module.End K V) (σ : E →+* K) (x : V) :
    x ∈ eigSp ρ σ ↔ ∀ a : 𝓞 E, ρ a x = σ (a : E) • x := by sorry
