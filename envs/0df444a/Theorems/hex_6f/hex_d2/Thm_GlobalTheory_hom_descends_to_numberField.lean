-- Prove2me | Theorems.hex_6f.hex_d2.Thm_GlobalTheory_hom_descends_to_numberField
-- name    : GlobalTheory.hom_descends_to_numberField
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:37:46.266091+00:00
-- url     : https://prove2.me/theorems/6fd210c7-9c39-4744-b3ab-3312a6d5c9b3
-- title:
--   Global Theory: hom descends to number Field
-- statement:
--   The Global Theory construction uses the hom descends to number Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/PolCountableAndTangentExt.lean#L354-L407
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/PolCountableAndTangentExt.lean#L354-L407

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_0f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SpecialisationNumberFieldAndCountableValues
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory
open HomDescent Spread

theorem GlobalTheory.hom_descends_to_numberField : ThetaUnifAV → Out.PolBaseChangeSt →
    ∀ (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (P P' : Out.PolAV (Sp k))
    (f : (Over.pullback (spMap (algebraMap k ℂ))).obj P.A ⟶ (Over.pullback (spMap (algebraMap k ℂ))).obj P'.A),
    IsMonHom f →
  ∃ (K₁ : IntermediateField k ℂ)
    (f₁ : (Over.pullback (spMap (algebraMap k K₁))).obj P.A ⟶ (Over.pullback (spMap (algebraMap k K₁))).obj P'.A)
    (j : pullback P.A.hom (spMap (algebraMap k ℂ)) ⟶ pullback P.A.hom (spMap (algebraMap k K₁))),
    FiniteDimensional k K₁ ∧ IsMonHom f₁ ∧ j ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    j ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap K₁.val.toRingHom ∧
    j ≫ f₁.left ≫ pullback.fst _ _ = f.left ≫ pullback.fst _ _ := by sorry
