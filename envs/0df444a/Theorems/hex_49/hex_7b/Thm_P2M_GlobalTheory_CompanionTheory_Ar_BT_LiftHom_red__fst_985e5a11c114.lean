-- Prove2me | Theorems.hex_49.hex_7b.Thm_P2M_GlobalTheory_CompanionTheory_Ar_BT_LiftHom_red__fst_985e5a11c114
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_BT_LiftHom_red__fst_985e5a11c114
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:48:26.537665+00:00
-- url     : https://prove2.me/theorems/497ba606-2b5c-53b4-9cde-d91e63517de9
-- title:
--   P2 M Global Theory Companion Theory Ar BT Lift Hom red  fst 985e5a11c114: P2 M Global Theory Companion Theory Ar BT Lift Hom red  fst 985e5a11c114
-- statement:
--   The P2 M Global Theory Companion Theory Ar BT Lift Hom red  fst 985e5a11c114 construction uses the P2 M Global Theory Companion Theory Ar BT Lift Hom red  fst 985e5a11c114 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ThickeningGroupHomExtends.lean#L41-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ThickeningGroupHomExtends.lean#L41-L53

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_17.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionEmbeddingGeometricPoints
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_77.hex_11.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicColimitOfFactor
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AdicCompleteAlgebraLiftingUniqueStatement
import Definitions.hex_cc.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThickeningGroupHomExtends
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.LiftHom
open GlobalTheory.AdicColimit
variable {R : Type} [CommRing R] (I : Ideal R)
variable (A : Type) [CommRing A] [Algebra R A]

theorem P2M_GlobalTheory_CompanionTheory_Ar_BT_LiftHom_red__fst_985e5a11c114 (e : ℕ) : redι I A e ≫ thickι I e (specOver A) =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((I ^ (e + 1)).map (algebraMap R A)))) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«BT».«LiftHom».«redι_fst» := P2M_GlobalTheory_CompanionTheory_Ar_BT_LiftHom_red__fst_985e5a11c114
