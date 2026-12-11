-- Prove2me | Theorems.hex_6f.hex_ab.Thm_GlobalTheory_AddLineField_additive_eq_lam_of_ample
-- name    : GlobalTheory.AddLineField.additive_eq_lam_of_ample
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T09:45:02.281477+00:00
-- url     : https://prove2.me/theorems/6fabd486-1cba-5dc1-8f2d-53cadf9e9ca9
-- title:
--   Add Line Field: additive eq lam of ample
-- statement:
--   The Add Line Field construction uses the additive eq lam of ample property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveLineBundleEqMumfordLambdaOfAmpleAlgClose.lean#L22-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveLineBundleEqMumfordLambdaOfAmpleAlgClose.lean#L22-L104

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_f6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPointPrimitiveBundleEqTranslatePpav
import Definitions.hex_bd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FlatKernelPolarisationCosetsOverDVR
import Definitions.hex_27.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGenThetaOfIsProjBy
import Definitions.hex_bf.hex_55.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_VeryAmpleByOfRelAmple
import Definitions.hex_7a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KernelFiniteFlatHolds
import Definitions.hex_78.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleProductAcyclicOverAffineFiniteClosedStatement
import Definitions.hex_e7.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOfLineBundleRationalPointsFiniteClosedStatement
import Definitions.hex_da.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveLineBundleEqMumfordLambdaOfAmpleAlgClose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AddLineField
open GlobalTheory.PrimitiveOverField

theorem GlobalTheory.AddLineField.additive_eq_lam_of_ample : ∀ (K : Type) [Field K] [IsAlgClosed K] (A : Over (Sp K)) [GrpObj A], IsAbelianScheme A → ∀ L : LB A.left, L.IsLB → Out.RelAmple A L → ∀ N : LB (A ⊗ 𝟙_ (Over (Sp K))).left, Fam A N → ∃ a : 𝟙_ (Over (Sp K)) ⟶ A, Same A N (abelian₂ A L) (𝟙 _) a := by sorry
