-- Prove2me | Theorems.hex_d9.hex_41.Thm_UpperTheory_admissible_flag_valuation
-- name    : UpperTheory.admissible_flag_valuation
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T06:56:58.205635+00:00
-- url     : https://prove2.me/theorems/d941bf16-5d35-5b49-8c4e-b57074e432ab
-- title:
--   Upper Theory: admissible flag valuation
-- statement:
--   The Upper Theory construction uses the admissible flag valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/AdmissibleFlagValuation.lean#L46-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/AdmissibleFlagValuation.lean#L46-L112

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_cf.hex_b7.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsStalkPointLift
import Definitions.hex_99.hex_d2.Def_Development_AutomorphicArithmetic_DivisorFrames_TransitionLocalFrame
import Definitions.hex_a5.hex_6e.Def_Development_AutomorphicArithmetic_DivisorFrames_FrameModelsCompat
import Definitions.hex_63.hex_9b.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagStalkFrame
import Definitions.hex_84.hex_0a.Def_Development_AutomorphicArithmetic_DivisorFrames_TangentModelsCompat
import Definitions.hex_20.hex_77.Def_Development_AutomorphicArithmetic_DivisorFrames_AdmissibleFlagValuation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_e4.hex_dc.Thm_GlobalTheory_CompHt_IsHTFrameCp_mem
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
import Theorems.hex_96.hex_b7.Thm_GlobalTheory_HilbertSamuel_Data_MulStable_mem
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_f3.hex_ce.Thm_GlobalTheory_ProjBlowup_Proportional_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_ShFam_Descent_BM_comp
import Theorems.hex_8f.hex_29.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp
open scoped Classical

theorem UpperTheory.admissible_flag_valuation :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ) (Y : LocalSystem Xo p W) (i₀ : Idx H p) (Z : LocM.Mdl Y i₀) (O : Type) [CommRing O] (β : O →+* i₀.c.F) (T : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model (Xo i₀.l) i₀.c β) (F : Type) [Field F] [NumberField F] (e : F ≃+* i₀.c.F) (Φ : FlagCpt T e) (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] (b : 𝓞 F →+* O') (B : Vert.Model O') (μ : Match Φ.Y b B) (q : B.X ⟶ Z.X) (a : Fin Z.m) (τ : (Y Z.i).X ⟶ (Y i₀).X) (mu : SABMap (Y Z.i).t (Y i₀).t τ) (y : μ.U.toScheme ⟶ (Xo i₀.l).XF i₀.c) (ψ : Γ(Z.X, (Z.U a).1) →+* B.X.functionField) (f : i₀.c.F →+* B.X.functionField) (g : EigFrame T f ((μ.U.fromSpecStalkOfMem _ μ.mem ≫ μ.h) ≫ Φ.π ≫ genι T)) (x : Pad.Letter Dw) (c₀ : B.X.functionFieldˣ), μ.U ≤ q ⁻¹ᵁ (Z.U a).1 → LocM.IsTrans i₀ Z.i τ mu → y ≫ (Y i₀).j = μ.U.ι ≫ q ≫ Z.π ≫ τ → y ≫ T.jQ = μ.h ≫ Φ.π → spMap ψ ≫ Z.chart a = B.X.fromSpecStalk (genericPoint _) ≫ q → (∀ σ i, Transp T (Y i₀) (μ.U.fromSpecStalkOfMem _ μ.mem ≫ y) (g.v σ i) ((Z.fr a).bc ψ σ i ≫ mu.φ)) → (∀ y₀ : Φ.Y.X, (∀ σ, Pull.Tri (k := B.X.functionField) T.t ((μ.U.fromSpecStalkOfMem _ μ.mem ≫ μ.h) ≫ Φ.π ≫ genι T) (Vecs.bc (μ.φ.comp (algebraMap (Φ.Y.X.presheaf.stalk y₀) Φ.Y.X.functionField)) (GlobalTheory.LineNorm.fr Φ y₀).v σ) (g.v σ)) ∧ ∀ cf : Fin (Dw.mult x.1) → B.X.functionField, IsCombAtG T.t ((μ.U.fromSpecStalkOfMem _ μ.mem ≫ μ.h) ≫ Φ.π ≫ genι T) (Vecs.bc (μ.φ.comp (algebraMap (Φ.Y.X.presheaf.stalk y₀) Φ.Y.X.functionField)) (GlobalTheory.LineNorm.fr Φ y₀).v x.1) cf (g.v x.1 x.2) → cf x.2 * (c₀ : B.X.functionField) = μ.φ (GlobalTheory.LineNorm.dg Φ y₀ x.1 x.2 : Φ.Y.Fn)) → ∀ (k : Type) [Field k] (z : Sp k ⟶ μ.U.toScheme) (y₁ : Sp k ⟶ Φ.Y.X), z ≫ μ.h = y₁ → ∃ (s : B.X.functionField) (φ' : Γ(Z.X, (Z.U a).1) →+* k) (f' : i₀.c.F →+* k) (u : Vecs Dw T.t k) (cf : Fin (Dw.mult x.1) → k), UnitAt (below (z ≫ μ.U.ι)) s ∧ s * (c₀ : B.X.functionField) = μ.φ (GlobalTheory.LineNorm.dg Φ (below y₁) x.1 x.2 : Φ.Y.Fn) ∧ TrueGeo.valAt (z ≫ μ.U.ι) s = cf x.2 ∧ spMap φ' ≫ Z.chart a = (z ≫ μ.U.ι) ≫ q ∧ (z ≫ y) ≫ pullback.snd _ _ = spMap f' ∧ LocM.IsFrame T.t f' ((z ≫ y) ≫ T.j) u ∧ LocM.IsFrame T.t f' ((z ≫ y) ≫ T.j) (Vecs.bc (Scheme.stalkClosedPointTo y₁).hom (GlobalTheory.LineNorm.fr Φ (below y₁)).v) ∧ (∀ σ m, Transp T (Y i₀) (z ≫ y) (u σ m) ((Z.fr a).bc φ' σ m ≫ mu.φ)) ∧ (∀ σ, Pull.Tri T.t ((z ≫ y) ≫ T.j) (Vecs.bc (Scheme.stalkClosedPointTo y₁).hom (GlobalTheory.LineNorm.fr Φ (below y₁)).v σ) (u σ)) ∧ IsCombAtG T.t ((z ≫ y) ≫ T.j) (Vecs.bc (Scheme.stalkClosedPointTo y₁).hom (GlobalTheory.LineNorm.fr Φ (below y₁)).v x.1) cf (u x.1 x.2) := by sorry
