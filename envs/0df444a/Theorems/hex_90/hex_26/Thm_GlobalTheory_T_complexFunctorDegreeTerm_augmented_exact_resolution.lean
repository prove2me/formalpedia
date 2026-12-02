-- Prove2me | Theorems.hex_90.hex_26.Thm_GlobalTheory_T_complexFunctorDegreeTerm_augmented_exact_resolution
-- name    : GlobalTheory.T.complexFunctorDegreeTerm_augmented_exact_resolution
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:41:23.355594+00:00
-- url     : https://prove2.me/theorems/9026cf28-7357-5d41-ad80-85195a95fc3b
-- title:
--   T: complex Functor Degree Term augmented exact resolution
-- statement:
--   The T construction uses the complex Functor Degree Term augmented exact resolution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexFunctorDegreeTermAugmentedExactResolutionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexFunctorDegreeTermAugmentedExactResolutionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_64.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexFunctorDegreeTermAugmentedExactResolution
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexFunctorDegreeTermAugmentedExactResolutionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.complexFunctorDegreeTerm_augmented_exact_resolution : ∀ (R : Type) [CommRing R] (F : Shv R) (T : Type 1) [Category.{0} T] (Φ : T ⥤ Spcᵒᵖ) (U : T) (X : CosimplicialObject T) (a : (CosimplicialObject.const T).obj U ⟶ X), Hyp R Φ a → ∀ n, WExact (term (Φ ⋙ HC R F) n) a := by sorry
