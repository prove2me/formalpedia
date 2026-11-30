-- Prove2me | Theorems.hex_8e.hex_3d.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_span_mul_mem
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.span_mul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:46:03.947192+00:00
-- url     : https://prove2.me/theorems/8e3d8565-4c3f-5bad-a7f5-960508ab05d9
-- title:
--   Standard Monomial Space: span mul mem
-- statement:
--   The Standard Monomial Space construction uses the span mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L878-L891
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L878-L891

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.span_mul_mem {R A B C : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [CommRing C]
    [Algebra R C] (φ : A →ₐ[R] C) (ψ : B →ₐ[R] C) (Sa : Set A) (Sb : Set B) (X : Submodule R C)
    (h : ∀ x ∈ Sa, ∀ y ∈ Sb, φ x * ψ y ∈ X) {a : A} (ha : a ∈ Submodule.span R Sa) {b : B}
    (hb : b ∈ Submodule.span R Sb) : φ a * ψ b ∈ X := by sorry
