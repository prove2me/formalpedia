-- Prove2me | Theorems.hex_7b.hex_a3.Thm_GlobalTheory_CokerProj_projective_iff_of_exact
-- name    : GlobalTheory.CokerProj.projective_iff_of_exact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:06:33.297554+00:00
-- url     : https://prove2.me/theorems/7ba3b10a-00fc-5d9f-a4dc-72779173ad2d
-- title:
--   Coker Proj: projective iff of exact
-- statement:
--   The Coker Proj construction uses the projective iff of exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveBaseChangeIff.lean#L8-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveBaseChangeIff.lean#L8-L43

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_0e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBaseChangeIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.CokerProj

theorem GlobalTheory.CokerProj.projective_iff_of_exact {S : Type} [CommRing S] {F₁ F₀ P : Type}
    [AddCommGroup F₁] [Module S F₁] [AddCommGroup F₀] [Module S F₀] [AddCommGroup P] [Module S P]
    [Module.Projective S F₀] (f : F₁ →ₗ[S] F₀) (π : F₀ →ₗ[S] P) (hπ : Function.Surjective π)
    (hex : Function.Exact f π) :
    Module.Projective S P ↔ ∃ w : F₀ →ₗ[S] F₁, f ∘ₗ w ∘ₗ f = f := by sorry
