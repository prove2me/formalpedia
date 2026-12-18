-- Prove2me | Theorems.hex_8a.hex_38.Thm_GlobalTheory_BcRead_classifyingMap
-- name    : GlobalTheory.BcRead.classifyingMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:35:21.992487+00:00
-- url     : https://prove2.me/theorems/8a38ee7e-b4bf-5231-acdc-7a6dd84b3c9a
-- title:
--   Bc Read: classifying Map
-- statement:
--   The Bc Read construction uses the classifying Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticBundleNormalBaseSetup.lean#L42-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticBundleNormalBaseSetup.lean#L42-L222

import Mathlib
import Definitions.hex_c3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMat
import Definitions.hex_2b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomOfGeneric
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceComponentUniquePointEachFlag
import Definitions.hex_6e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalAdaptedSectionsStatement
import Definitions.hex_67.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixOfAdaptedCoordinatesStatement
import Definitions.hex_99.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixUniqueUpToTriangularStatement
import Definitions.hex_f4.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixChangeOfFrameStatement
import Definitions.hex_b7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixGradedQuotientStatement
import Definitions.hex_bb.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagOfInvertibleMatrixStatement
import Definitions.hex_ac.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixStepIsomorphismStatement
import Definitions.hex_04.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixTransportFibreStatement
import Definitions.hex_e8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagBundleRankDualStatement
import Definitions.hex_9f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagBundleFamilyStatement
import Definitions.hex_36.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagBundleFamilyDualStatement
import Definitions.hex_53.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagFamilyChernLimitStatement
import Definitions.hex_cc.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagFamilyHeightStatement
import Definitions.hex_90.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieFramesPullbackGenericStatement
import Definitions.hex_90.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbBBijectiveStatement
import Definitions.hex_1d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationPointExtensionStatement
import Definitions.hex_ed.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationValuativeStatement
import Definitions.hex_5a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizationUnfoldingFreeStatement
import Definitions.hex_c9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuativeCriterionExtensionStatement
import Definitions.hex_ee.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionOfStalkwiseLiftsStatement
import Definitions.hex_d6.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfProperInjectivePointsStatement
import Definitions.hex_6c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationSeparatedProperStatement
import Definitions.hex_b0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationGenericLiftStatement
import Definitions.hex_6b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSurjectiveLiftAlgClosedStatement
import Definitions.hex_19.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationFunctionFieldStatement
import Definitions.hex_42.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalOfGenericFibrePullbackStatement
import Definitions.hex_e2.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticBundleNormalBaseSetup
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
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
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar
open GlobalTheory.FlagCls
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem GlobalTheory.BcRead.classifyingMap : Hypotheses2 → HypothesesH → RegularAlteration →
  ∀ (D : D7) (O : Setup D) (hO : O.Core) (P : Finset ℕ) (R : ℝ) (hR : 2 ≤ R) (c : O.s.Comp)
    (Bs : Scheme.{0}) [IsIntegral Bs] (q : Bs ⟶ Sp (𝓞 D.what₂.LL)) (arq : IsArithVar q (dimGr D.what₂.Tau O.N O.j))
    (nBs : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme Bs) (E : D.what₂.Tau × Bool → Bs.Modules)
    (h : ∀ a, VMetric q (E a) (rkB D.what₂.Tau O.N O.j a)) (H : ∀ a, (h a).IsCInf)
    (Bg : Scheme.{0}) (jB : Bg ⟶ Bs) (πB : Bg ⟶ gen O.s.T.Z)
    (u : ∀ a, FrAssign O.s.T.Z (E a) (rkB D.what₂.Tau O.N O.j a) jB)
    (hG : GlobalTheory.BcRead.LieGen O c q E jB πB u) (hF : GlobalTheory.BcRead.LieFin O P E jB πB u)
    (hI : GlobalTheory.BcRead.LieInf O R c q E h jB πB u)
    (Y₀ : Scheme.{0}) [IsIntegral Y₀] (π₀ : Y₀ ⟶ Bs)
    (fl₀ : ∀ a, Vert.Flag ((Scheme.Modules.pullback π₀).obj (E a)) (rkB D.what₂.Tau O.N O.j a))
    (hfb : IsFlagBundle π₀ E (rkB D.what₂.Tau O.N O.j) fl₀) (ar₀ : IsArithVar (π₀ ≫ q) (O.var c).dim)
    (n₀ : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme Y₀)
    (G : Scheme.{0}) [IsIntegral G] (j : G ⟶ Y₀) (s : G ⟶ Sp D.what₂.LL)
    (_ : IsPullback j s (π₀ ≫ q) (spMap (algebraMap (𝓞 D.what₂.LL) D.what₂.LL)))
    (jG : G ⟶ Bg) (_ : jG ≫ jB = j ≫ π₀) (_ : jG ≫ πB ≫ genStr O.s.T.Z ≫ spMap O.κ.e.toRingHom = s),
  ∃ (πG : G ⟶ (O.var c).X) (φ : (O.var c).Fn →+* G.functionField),
    jG ≫ πB = πG ≫ (O.Φ.C c).π ∧ IsFinite πG ∧ Surjective πG ∧
    G.fromSpecStalk (genericPoint G) ≫ πG = spMap φ ≫ (O.var c).X.fromSpecStalk (genericPoint (O.var c).X) ∧
    ∀ a (hr : rkB D.what₂.Tau O.N O.j a = O.S.Dw.mult (embB D a)),
      GlobalTheory.FlagCov.FlagAgree (fun a => (h a).isVB) jB πB u π₀ fl₀ j φ jG a hr := by sorry
