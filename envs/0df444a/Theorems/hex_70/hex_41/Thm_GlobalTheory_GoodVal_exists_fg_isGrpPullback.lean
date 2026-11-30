-- Prove2me | Theorems.hex_70.hex_41.Thm_GlobalTheory_GoodVal_exists_fg_isGrpPullback
-- name    : GlobalTheory.GoodVal.exists_fg_isGrpPullback
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:51:02.963674+00:00
-- url     : https://prove2.me/theorems/7041672d-b719-5830-a59d-9d9c5b32a138
-- title:
--   Good Val: exists fg is Grp Pullback
-- statement:
--   The Good Val construction uses the exists fg is Grp Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/RangeSubsetAbelianLocusOfGoodReduction.lean#L104-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/RangeSubsetAbelianLocusOfGoodReduction.lean#L104-L152

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_41.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GroupSchemeMorphismDescends
import Definitions.hex_e5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsMonHomIffOfIsGrpPullback
import Definitions.hex_e4.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothGrpSchemeDescendsToFgSubring
import Definitions.hex_e8.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomDescendsToFgIntermediateField
import Definitions.hex_ae.hex_52.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeSubsetAbelianLocusOfGoodReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.GoodVal

theorem GlobalTheory.GoodVal.exists_fg_isGrpPullback {K C : Type} [Field K] [Field C] [Algebra K C] (A₁ B₁ : Over (Sp K)) [GrpObj A₁]
    [GrpObj B₁] [LocallyOfFiniteType A₁.hom] [QuasiCompact A₁.hom] [IsSeparated A₁.hom] [LocallyOfFiniteType B₁.hom]
    {A : Over (Sp C)} [GrpObj A] {φ : A.left ⟶ A₁.left} {ψ : A.left ⟶ B₁.left}
    (hφ : IsGrpPullback A A₁ (spMap (algebraMap K C)) φ) (hψ : IsGrpPullback A B₁ (spMap (algebraMap K C)) ψ) :
    ∃ (L : IntermediateField K C) (e : (Over.pullback (spMap (algebraMap K L))).obj A₁ ≅
      (Over.pullback (spMap (algebraMap K L))).obj B₁), L.FG ∧ IsMonHom e.hom := by sorry
