-- Prove2me | Theorems.hex_58.hex_1d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HTL_eigProj_dual
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HTL.eigProj_dual
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:01:13.01741+00:00
-- url     : https://prove2.me/theorems/581d7f05-bf7c-5f9c-98d3-d7bbb7b2856e
-- title:
--   HTL: eig Proj dual
-- statement:
--   The HTL construction uses the eig Proj dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsExtendLin.lean#L99-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsExtendLin.lean#L99-L103

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_f9.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsExtendLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.HTL
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ} {Li : Type} [AddCommGroup Li] [Module K Li]
  (D : HTChart A K c p R N (Module.Dual K Li)) (ρ : 𝓞 E →+* Module.End K Li)

theorem GlobalTheory.CompanionTheory.Ar.Flat.HTL.eigProj_dual (hact : ∀ (a : 𝓞 E) (w : Module.Dual K Li), D.ρΩ a w = w ∘ₗ ρ (RingOfIntegers.mapRingEquiv c a))
    (σ : E →+* K) (w : Module.Dual K Li) :
    eigProj D.ρΩ σ w = w ∘ₗ eigProj (ρ.comp (RingOfIntegers.mapRingEquiv c : 𝓞 E →+* 𝓞 E)) σ := by sorry
