-- Prove2me | Theorems.hex_c6.hex_ae.Thm_GlobalTheory_ZariskiSections_bijective_of_finite_of_fractionRing
-- name    : GlobalTheory.ZariskiSections.bijective_of_finite_of_fractionRing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:43:24.645481+00:00
-- url     : https://prove2.me/theorems/c6ae2099-2812-53e2-94a0-affe06891a73
-- title:
--   Zariski Sections: bijective of finite of fraction Ring
-- statement:
--   The Zariski Sections construction uses the bijective of finite of fraction Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveSectionsPreimageAffineProperBirational.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveSectionsPreimageAffineProperBirational.lean#L11-L21

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_ba.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProjOverOfIsProjOverBase
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_52.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveSectionsPreimageAffineProperBirational
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open TopologicalSpace
open GlobalTheory GlobalTheory.ZariskiSections

theorem GlobalTheory.ZariskiSections.bijective_of_finite_of_fractionRing {A B K : Type} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing B] [Field K] [Algebra A K] [IsFractionRing A K]
    (φ : A →+* B) (hφ : φ.Finite) (θ : B →+* K) (hθ : Function.Injective θ)
    (h : ∀ a, θ (φ a) = algebraMap A K a) : Function.Bijective φ := by sorry
