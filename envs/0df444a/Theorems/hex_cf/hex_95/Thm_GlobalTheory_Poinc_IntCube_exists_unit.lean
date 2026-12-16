-- Prove2me | Theorems.hex_cf.hex_95.Thm_GlobalTheory_Poinc_IntCube_exists_unit
-- name    : GlobalTheory.Poinc.IntCube.exists_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:48:07.342726+00:00
-- url     : https://prove2.me/theorems/cf956289-5157-5645-9bfb-6fce6e33222c
-- title:
--   Int Cube: exists unit
-- statement:
--   The Int Cube construction uses the exists unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralFramesRespectCubicalStructures.lean#L78-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralFramesRespectCubicalStructures.lean#L78-L110

import Mathlib
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumFConstMul
import Definitions.hex_b5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefTwistPull
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_04.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HRedFst
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralGeneratorRigidificationAllLevels
import Definitions.hex_44.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CubBoxVal
import Definitions.hex_56.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiScalarsRelationsUpToBaseUnits
import Definitions.hex_75.hex_44.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValEqOfLevels
import Definitions.hex_23.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFramesRespectCubicalStructures
import Theorems.hex_87.hex_23.Thm_GlobalTheory_AmpModel_exists_unit
import Theorems.hex_46.hex_bb.Thm_GlobalTheory_AssocDescent_exists_unit
import Theorems.hex_35.hex_28.Thm_GlobalTheory_CoordSep_IsThetaFam_exists_unit
import Theorems.hex_40.hex_07.Thm_GlobalTheory_ExtendLineBundle_exists_unit
import Theorems.hex_35.hex_64.Thm_GlobalTheory_FourthSide_exists_unit
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_FrameCmp_GeoCmp_exists_unit
import Theorems.hex_e9.hex_07.Thm_GlobalTheory_FrameCmp_TraitCmp_exists_unit
import Theorems.hex_d4.hex_47.Thm_GlobalTheory_GenLimit_exists_unit
import Theorems.hex_f9.hex_8c.Thm_GlobalTheory_GeneratorLaw_Rep_exists_unit
import Theorems.hex_a7.hex_aa.Thm_GlobalTheory_KeyOnPol_exists_unit
import Theorems.hex_64.hex_24.Thm_GlobalTheory_LevelComparison_exists_unit
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_79.hex_5b.Thm_GlobalTheory_MapToProj_exists_unit
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_e5.hex_40.Thm_GlobalTheory_SS_LiftTorus_exists_unit
import Theorems.hex_a1.hex_9c.Thm_GlobalTheory_SecLift_exists_unit
import Theorems.hex_4b.hex_39.Thm_GlobalTheory_Specialise_HasCoords_exists_unit
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_86.hex_ea.Thm_GlobalTheory_TorusCube_HasVal_exists_unit
import Theorems.hex_be.hex_10.Thm_GlobalTheory_UT_PrimPull_exists_unit
import Theorems.hex_ba.hex_10.Thm_GlobalTheory_ZH_CrdIso_exists_unit
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_ab.hex_b6.Thm_GlobalTheory_ZH_PowSec_exists_unit
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep
open GlobalTheory.Poinc.Tors
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.IntCube
open GlobalTheory.Poinc.IntEval GlobalTheory.WCub
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {T : Over S}

theorem GlobalTheory.Poinc.IntCube.exists_unit {L : RigLB G} (c : CubicalStr G L) {p : Finset (Fin 3) → (T ⟶ G)} (hp : IsCube p)
    {K : Type} [Fintype K] {φ : Finset (Fin 3) → K → (T.left ⟶ G.left)} {ε : K → ℤ}
    (hφ : ∀ (U : Type) [CommGroup U] (F : (T.left ⟶ G.left) → U), ∃ d : U, ∀ I,
      ∏ k, F (φ I k) ^ ε k = F (p I).left * d)
    (a : ∀ I, LB.Gen (LB.LinComb L.L (φ I) ε)) (ha : ∀ I, (a I).IsGen) :
    ∃ u : Γ(T.left, ⊤)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ T.left) (z : Z) (J), Good L.L z J →
      val (a {0, 1, 2}) r z J * val (a {0}) r z J * val (a {1}) r z J * val (a {2}) r z J =
        gm r z ⊤ u * (val (L := L.L) (φ := thφ G (x3 G)) (ε := thε) c.t
          (r ≫ (lift (p {0}) (lift (p {1}) (p {2}))).left) z J *
          (val (a {0, 1}) r z J * val (a {0, 2}) r z J * val (a {1, 2}) r z J * val (a ∅) r z J)) := by sorry
