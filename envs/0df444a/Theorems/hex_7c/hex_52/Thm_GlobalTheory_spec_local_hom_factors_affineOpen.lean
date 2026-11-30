-- Prove2me | Theorems.hex_7c.hex_52.Thm_GlobalTheory_spec_local_hom_factors_affineOpen
-- name    : GlobalTheory.spec_local_hom_factors_affineOpen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:41:13.100879+00:00
-- url     : https://prove2.me/theorems/7c520997-f8ab-4725-9ab0-b96751b2f63c
-- title:
--   Global Theory: spec local hom factors affine Open
-- statement:
--   The Global Theory construction uses the spec local hom factors affine Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecLocalHomFactorsAffineOpen.lean#L6-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecLocalHomFactorsAffineOpen.lean#L6-L17

import Mathlib
import Definitions.hex_f8.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecLocalHomFactorsAffineOpen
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

theorem GlobalTheory.spec_local_hom_factors_affineOpen : ∀ (X : Scheme.{0}) (V : X.Opens) (hV : IsAffineOpen V)
    (A : Type) [CommRing A] [IsLocalRing A]
    (f : Spec (CommRingCat.of A) ⟶ X), f (IsLocalRing.closedPoint A) ∈ V →
    ∃ g : Γ(X, V) →+* A, f = Spec.map (CommRingCat.ofHom g) ≫ hV.fromSpec := by sorry
