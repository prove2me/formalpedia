-- Prove2me | Theorems.hex_c9.hex_61.Thm_GlobalTheory_HTLine_Ratio_exists_ratio
-- name    : GlobalTheory.HTLine.Ratio.exists_ratio
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:25:18.973478+00:00
-- url     : https://prove2.me/theorems/c9615ff7-53fb-5dba-92c7-914a58374db8
-- title:
--   Ratio: exists ratio
-- statement:
--   The Ratio construction uses the exists ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasRatioOfHasDRGalois.lean#L150-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasRatioOfHasDRGalois.lean#L150-L190

import Mathlib
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
import Definitions.hex_92.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineDomainFrameHasDRStatement
import Definitions.hex_57.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityAndPValuationStatement
import Definitions.hex_41.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitTorsOfGenericLevelStatement
import Definitions.hex_7e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentBasisOfSplitTorsionStatement
import Definitions.hex_e0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralFrameResidueStatement
import Definitions.hex_21.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PresentationTangentCombinationStatement
import Definitions.hex_c4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasRatioOfHasDRGalois
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_5d.hex_c5.Thm_GlobalTheory_BoxExpansion_exists_ratio
import Theorems.hex_fe.hex_83.Thm_GlobalTheory_CommutatorPairing_exists_ratio
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_21.hex_9c.Thm_GlobalTheory_CoordReduction_exists_ratio
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_05.hex_38.Thm_GlobalTheory_EquivDesc_exists_ratio
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_43.hex_5c.Thm_GlobalTheory_FieldDescentGen_exists_ratio
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_f5.hex_a3.Thm_GlobalTheory_FormalPoint_exists_ratio
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_8e.hex_3a.Thm_GlobalTheory_GenericTriv_exists_ratio
import Theorems.hex_55.hex_b6.Thm_GlobalTheory_GoodPoint_exists_ratio
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_IntegralJets_exists_ratio
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_82.hex_b0.Thm_GlobalTheory_IsoDesc_IsQuot_exists_ratio
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_77.hex_66.Thm_GlobalTheory_PreUnifLocal_exists_ratio
import Theorems.hex_3f.hex_88.Thm_GlobalTheory_PreUnif_exists_ratio
import Theorems.hex_f3.hex_ce.Thm_GlobalTheory_ProjBlowup_Proportional_comp
import Theorems.hex_a9.hex_1b.Thm_GlobalTheory_PsiExists_exists_ratio
import Theorems.hex_bf.hex_28.Thm_GlobalTheory_PsiScalUnit_exists_ratio
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_76.hex_24.Thm_GlobalTheory_QkPairing_exists_ratio
import Theorems.hex_32.hex_23.Thm_GlobalTheory_RankBundle_exists_ratio
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_42.hex_b4.Thm_GlobalTheory_RigidLinearisation_exists_ratio
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_47.hex_d7.Thm_GlobalTheory_SS_OrdTwist_exists_ratio
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_2a.hex_d9.Thm_GlobalTheory_SectionRatio_exists_ratio
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_8f.hex_29.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_comp
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_64.hex_0e.Thm_GlobalTheory_SymLiftOdd_exists_ratio
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_c3.hex_99.Thm_GlobalTheory_ThetaAct_exists_ratio
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_8f.hex_10.Thm_GlobalTheory_ThetaLocal_exists_ratio
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_37.hex_a7.Thm_GlobalTheory_ThetaSpecialise_exists_ratio
import Theorems.hex_33.hex_e4.Thm_GlobalTheory_TorsionZero_exists_ratio
import Theorems.hex_1e.hex_b7.Thm_GlobalTheory_TorusInvariance_exists_ratio
import Theorems.hex_ef.hex_1e.Thm_GlobalTheory_TripleMap_exists_ratio
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_40.hex_17.Thm_GlobalTheory_UT_PullDescent_exists_ratio
import Theorems.hex_b5.hex_f3.Thm_GlobalTheory_UT_SymLiftPhi_exists_ratio
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_72.hex_f8.Thm_GlobalTheory_UU_IntGen_exists_ratio
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_b0.hex_e7.Thm_GlobalTheory_Unif_RigidifyIso_exists_ratio
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_a2.hex_a2.Thm_GlobalTheory_VeryAmplePow_exists_ratio
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_c8.hex_40.Thm_GlobalTheory_WeilMul_exists_ratio
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_9a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_exists_ratio
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.HTLine GlobalTheory.HTLine.Ratio
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
open GlobalTheory.ShFam.Pad.Pull

theorem GlobalTheory.HTLine.Ratio.exists_ratio (hB : HTBoundSt) (hp : p.Prime) (Z : Mdl Y i₀) (hty : ∀ τ n, n ≤ Dw.mult τ → n ∈ Z.ty τ)
    {U : Z.X.Opens} (hU : IsAffineOpen U) {w : Vecs Dw (Y Z.i).t Γ(Z.X, U)} (hw : IntFrame Z hU w)
    {st : ((E →+* ℂ) × ℕ) ⊕ ℕ} {x : Letter Dw} (hx : letterOf Dw st = some x) {n : ℕ}
    (fam : Fin n → (Sp (DualNumber Γ(Z.X, U)) ⟶ (Y Z.i).t.G.left)) (i : Fin n) (c : ℝ) (a : Γ(Z.X, U))
    (ha : (p : Γ(Z.X, U)) ∈ (Ideal.span {a}).radical)
    (hc : ∀ (C : SCF p) (φ : Γ(Z.X, U) →+* ↥(intO ↥C.S)), Real.log ‖((φ a : ↥(intO ↥C.S)) : ↥C.S)‖ = -c)
    (hst : ∀ (y : Z.Pt) (b : Bool) (ψ : Γ(Z.X, U) →+* ↥y.C.S),
      lnStep (Y Z.i).t (y.gen ≫ Z.π) (w.bc ψ) p b st =
        Real.log (grNorm (Y Z.i).t (y.gen ≫ Z.π) (lat (Y Z.i).t p (y.gen ≫ Z.π) b)
          (fun j => spMap (dualMap ψ) ≫ fam j) i) - (if b then c else 0))
    (hg : ∀ b : Bool, ∃ (a₁ a₂ : ℕ) (A : Fin a₁ → Γ(Z.X, U)) (B : Fin a₂ → Γ(Z.X, U)),
      (p : Γ(Z.X, U)) ∈ (Ideal.span (Set.range A)).radical ∧ (p : Γ(Z.X, U)) ∈ (Ideal.span (Set.range B)).radical ∧
      ∀ (C : SCF p) (φ : Γ(Z.X, U) →+* ↥(intO ↥C.S)),
        grNorm (Y Z.i).t (spMap (intO ↥C.S).subtype ≫ spMap φ ≫ hU.fromSpec ≫ Z.π)
          (lat (Y Z.i).t p (spMap (intO ↥C.S).subtype ≫ spMap φ ≫ hU.fromSpec ≫ Z.π) b)
          (fun j => spMap (dualMap ((intO ↥C.S).subtype.comp φ)) ≫ fam j) i *
            ‖fun j => ((φ (B j) : ↥(intO ↥C.S)) : ↥C.S)‖ = ‖fun j => ((φ (A j) : ↥(intO ↥C.S)) : ↥C.S)‖) :
    ∃ (m m' : ℕ) (A : Fin m → Γ(Z.X, U)) (B : Fin m' → Γ(Z.X, U)), RatioAt Z st U A B := by sorry
