-- Prove2me | Theorems.hex_99.hex_cf.Thm_GlobalTheory_PairCovGen_exists_map
-- name    : GlobalTheory.PairCovGen.exists_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:39:57.039102+00:00
-- url     : https://prove2.me/theorems/99cfa571-6020-5966-9188-202299f70c75
-- title:
--   Pair Cov Gen: exists map
-- statement:
--   The Pair Cov Gen construction uses the exists map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenMetricComparisonNormal.lean#L198-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenMetricComparisonNormal.lean#L198-L365

import Mathlib
import Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairBaseIff
import Definitions.hex_c3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMat
import Definitions.hex_2b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomOfGeneric
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceComponentUniquePointEachFlag
import Definitions.hex_ee.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndepOfIsEigBasis
import Definitions.hex_46.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalAdaptedSections
import Definitions.hex_9d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixOfAdaptedCoordinates
import Definitions.hex_e7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixUniqueUpToTriangular
import Definitions.hex_16.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixGradedQuotient
import Definitions.hex_f1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagBundleFamily
import Definitions.hex_22.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagBundleFamilyDual
import Definitions.hex_a4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagFamilyChernLimit
import Definitions.hex_d7.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagFamilyHeight
import Definitions.hex_72.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationValuative
import Definitions.hex_b4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizationUnfoldingFree
import Definitions.hex_58.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionOfStalkwiseLifts
import Definitions.hex_78.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfProperInjectivePoints
import Definitions.hex_69.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationSeparatedProper
import Definitions.hex_f8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationGenericLift
import Definitions.hex_c0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSurjectiveLiftAlgClosed
import Definitions.hex_5a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationFunctionField
import Definitions.hex_8b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalOfGenericFibrePullback
import Definitions.hex_f1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenMetricComparisonNormal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_eb.hex_2e.Thm_GlobalTheory_AmpleCrit_exists_map
import Theorems.hex_e9.hex_50.Thm_GlobalTheory_ArcSeries_exists_map
import Theorems.hex_ea.hex_db.Thm_GlobalTheory_ConjPermutes_exists_map
import Theorems.hex_08.hex_f0.Thm_GlobalTheory_Ex_TorsMatch_exists_map
import Theorems.hex_30.hex_46.Thm_GlobalTheory_FlagChain_IsCov_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_2e.hex_49.Thm_GlobalTheory_TripleGlue_DensePart_exists_map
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
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TwoLat GlobalTheory.FlagCov
open scoped Classical
open GlobalTheory.FlagCls
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PairCovGen
open GlobalTheory.ShFam.Pad.Guard GlobalTheory.TangentOrigin GlobalTheory.FlagSec
set_option maxHeartbeats 1000000

theorem GlobalTheory.PairCovGen.exists_map {D : D7} {O : Setup D} (c : O.s.Comp) {Bs : Scheme.{0}} {q : Bs ⟶ Sp (𝓞 D.what₂.LL)}
    {E : (D.host.E →+* ℂ) → Bs.Modules} (hE : ∀ σ, IsVB (E σ) (O.S.Dw.mult σ))
    {Bg : Scheme.{0}} {jB : Bg ⟶ Bs} {πB : Bg ⟶ gen O.s.T.Z} (u : ∀ σ, FrAssign O.s.T.Z (E σ) (O.S.Dw.mult σ) jB)
    (hpB : IsPullback jB (πB ≫ genStr O.s.T.Z ≫ spMap O.κ.e.toRingHom) q (spMap (algebraMap (𝓞 D.what₂.LL) D.what₂.LL)))
    (hfB : IsFinite πB) (hrg : Set.range πB = Set.range (O.Φ.C c).π)
    (hLF : ∀ σ, IsLieFrames O.s.T.Z O.κ.e jB πB (E σ) _ σ false (u σ)) {Y₀ : Scheme.{0}} {π₀ : Y₀ ⟶ Bs}
    (fl₀ : ∀ σ, Vert.Flag ((Scheme.Modules.pullback π₀).obj (E σ)) (O.S.Dw.mult σ))
    (hfb : IsFlagBundle π₀ E O.S.Dw.mult fl₀) (ar₀ : IsArithVar (π₀ ≫ q) (O.var c).dim)
    (n₀ : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme Y₀) {G : Scheme.{0}} [IsIntegral G] {j : G ⟶ Y₀} {s : G ⟶ Sp D.what₂.LL}
    (hpb : IsPullback j s (π₀ ≫ q) (spMap (algebraMap (𝓞 D.what₂.LL) D.what₂.LL)))
    {jG : G ⟶ Bg} (hjG : jG ≫ jB = j ≫ π₀) (hs : jG ≫ πB ≫ genStr O.s.T.Z ≫ spMap O.κ.e.toRingHom = s) :
    ∃ (πG : G ⟶ (O.var c).X) (φ : (O.var c).Fn →+* G.functionField),
      jG ≫ πB = πG ≫ (O.Φ.C c).π ∧ πG ≫ (O.var c).str = s ∧ IsFinite πG ∧ Surjective πG ∧
      G.fromSpecStalk (genericPoint G) ≫ πG = spMap φ ≫ (O.var c).X.fromSpecStalk (genericPoint (O.var c).X) ∧
      ∃ (χ : O.κ.c.F →+* G.functionField) (x : Sp G.functionField ⟶ O.s.T.Z.X) (g : EigFrame O.s.T.Z χ x),
        (O.Φ.C c).f0.IsMap φ g ∧
        Bears O.s.T.Z id (fun _ => false) (fun _ => rfl) hE jB πB u π₀ fl₀ (genPt G ≫ j) (genPt G ≫ jG) g := by sorry
