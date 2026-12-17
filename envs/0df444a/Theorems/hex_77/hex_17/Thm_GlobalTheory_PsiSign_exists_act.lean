-- Prove2me | Theorems.hex_77.hex_17.Thm_GlobalTheory_PsiSign_exists_act
-- name    : GlobalTheory.PsiSign.exists_act
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:21:38.617435+00:00
-- url     : https://prove2.me/theorems/7717cecf-88b6-59f6-8954-351aaa662730
-- title:
--   Psi Sign: exists act
-- statement:
--   The Psi Sign construction uses the exists act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiEqTauOfBundlePrimitiveForEndomorphism.lean#L281-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiEqTauOfBundlePrimitiveForEndomorphism.lean#L281-L301

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_2d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRescalePsiW0
import Definitions.hex_6f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiFunctionEqThetaOfPrimitiveLineBundle
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_2d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FrameSqEqOfSymmetricThetaElement
import Definitions.hex_20.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LinearUniformisationTorsionMapIsLinear
import Definitions.hex_58.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenMulPullPowUnif
import Definitions.hex_7f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairing
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsThetaOfField
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_d3.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenProd
import Definitions.hex_15.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWFinal
import Definitions.hex_8c.hex_25.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_RepsXSt
import Definitions.hex_f3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymmetricThetaElementLevelFourSquareStatement
import Definitions.hex_68.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationBundleSymmetricPullbackOfUniformisatStatement
import Definitions.hex_fa.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetrySignsTwoTorsionRelationOfLbIsoStatement
import Definitions.hex_dc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiEqTauFromSignRelationFourTorsionStatement
import Definitions.hex_58.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiEqTauOfBundlePrimitiveForEndomorphism
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_8b.hex_15.Thm_GlobalTheory_ConstLie_exists_act
import Theorems.hex_08.hex_14.Thm_GlobalTheory_EndCalc_exists_act
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_83.hex_02.Thm_GlobalTheory_PELPeriod_exists_act
import Theorems.hex_06.hex_32.Thm_GlobalTheory_PeriodPoint_exists_act
import Theorems.hex_1b.hex_5b.Thm_GlobalTheory_ThetaAct_exists_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_fb.hex_78.Thm_GlobalTheory_ThetaSysOfObj_exists_act
import Theorems.hex_2e.hex_49.Thm_GlobalTheory_ToSplit_exists_act
import Theorems.hex_f4.hex_56.Thm_GlobalTheory_TorsionExt_exists_act
import Theorems.hex_88.hex_40.Thm_GlobalTheory_WtBundle_exists_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.PsiSign
open GlobalTheory.UT.SymFrame GlobalTheory.UT.PsiPull GlobalTheory.UT.CoefBasic

theorem GlobalTheory.PsiSign.exists_act : AllUF fun {R} _ _ {_} {D} {A} {G} _ _ U F _ _ => ∀ (O : Type) [CommRing O] [StarRing O]
    [Module O D.toPre.X] (o : D.toPre.OAct O) (oA : A.OAct O) (oG : RingAct G O), U.toUnifPre.OLinear O o oA oG →
    (∀ a, LBIso (cubeLB G ![fst G G ≫ oG.act a, snd G G] U.LG.L) (cubeLB G ![fst G G, snd G G ≫ oG.act (star a)] U.LG.L)) →
    ∀ (k : ℕ), 1 ≤ k → ∀ (p : QkPt D.toPre F k) (x : TFK (R := R) F ⟶ A.A), QkToAkU U.toUnifPre F k p x → ∀ a : O,
      ∃ q : QkPt D.toPre F k, q.y = a • p.y ∧ GtAct o a p.g q.g ∧ QkToAkU U.toUnifPre F k q (x ≫ oA.act a) := by sorry
