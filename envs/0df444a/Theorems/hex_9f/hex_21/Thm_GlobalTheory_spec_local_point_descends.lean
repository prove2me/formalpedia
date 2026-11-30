-- Prove2me | Theorems.hex_9f.hex_21.Thm_GlobalTheory_spec_local_point_descends
-- name    : GlobalTheory.spec_local_point_descends
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:41:15.974589+00:00
-- url     : https://prove2.me/theorems/9f21b0a3-f76b-482b-bfc6-3940a540df8a
-- title:
--   Global Theory: spec local point descends
-- statement:
--   The Global Theory construction uses the spec local point descends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalRingPointFiniteDescent.lean#L6-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalRingPointFiniteDescent.lean#L6-L60

import Mathlib
import Definitions.hex_3c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingPointFiniteDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open GlobalTheory

theorem GlobalTheory.spec_local_point_descends {R : Type} [CommRing R] [Algebra.FiniteType ℤ R] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] {T : Type} [CommRing T] [IsLocalRing T]
    (v : Spec (CommRingCat.of T) ⟶ X) :
    ∃ s : Finset T, ∀ (S : Type) [CommRing S] (φ : S →+* T), Function.Injective φ →
      (↑s : Set T) ⊆ Set.range φ → ∃ w : Spec (CommRingCat.of S) ⟶ X,
        Spec.map (CommRingCat.ofHom φ) ≫ w = v := by sorry
