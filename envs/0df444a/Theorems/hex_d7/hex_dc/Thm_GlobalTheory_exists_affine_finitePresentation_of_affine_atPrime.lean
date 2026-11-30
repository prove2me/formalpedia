-- Prove2me | Theorems.hex_d7.hex_dc.Thm_GlobalTheory_exists_affine_finitePresentation_of_affine_atPrime
-- name    : GlobalTheory.exists_affine_finitePresentation_of_affine_atPrime
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:36:43.824241+00:00
-- url     : https://prove2.me/theorems/d7dc9442-ddf5-5aa3-ae55-fb8758ea1542
-- title:
--   Global Theory: exists affine finite Presentation of affine at Prime
-- statement:
--   The Global Theory construction uses the exists affine finite Presentation of affine at Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineOpenPullbackLocalizationSpreads.lean#L14-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineOpenPullbackLocalizationSpreads.lean#L14-L55

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_1c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelativeAmpleSpreadFromLocalization
import Definitions.hex_02.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorProductAlgEquivOfIsPullbackSpec
import Definitions.hex_42.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOpenDescendsLocalizationPullbackStatement
import Definitions.hex_a9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenPullbackLocalizationSpreads
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
set_option backward.isDefEq.respectTransparency false

theorem GlobalTheory.exists_affine_finitePresentation_of_affine_atPrime : ∀ (R : Type) [CommRing R] (q : PrimeSpectrum R) (T : Scheme.{0}) (π : T ⟶ Sp R) [LocallyOfFinitePresentation π] [QuasiCompact π] [QuasiSeparated π] (C' : Type) [CommRing C'] [Algebra (Localization.AtPrime q.asIdeal) C'] (U' : (pullback π (spMap (algebraMap R (Localization.AtPrime q.asIdeal)))).Opens) (e' : Sp C' ≅ U'.toScheme), e'.hom ≫ U'.ι ≫ pullback.snd π (spMap (algebraMap R (Localization.AtPrime q.asIdeal))) = spMap (algebraMap (Localization.AtPrime q.asIdeal) C') → ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.FinitePresentation R B) (U₁ : T.Opens) (e₁ : Sp B ≅ U₁.toScheme), e₁.hom ≫ U₁.ι ≫ π = spMap (algebraMap R B) ∧ pullback.fst π (spMap (algebraMap R (Localization.AtPrime q.asIdeal))) ⁻¹ᵁ U₁ = U' ∧ Nonempty (((Localization.AtPrime q.asIdeal) ⊗[R] B) ≃ₐ[(Localization.AtPrime q.asIdeal)] C') := by sorry
