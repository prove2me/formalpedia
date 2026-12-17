-- Prove2me | Theorems.hex_9d.hex_b3.Thm_GlobalTheory_FlagEmb_DR_exists_cell
-- name    : GlobalTheory.FlagEmb.DR.exists_cell
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:17:50.281989+00:00
-- url     : https://prove2.me/theorems/9db3e5d8-c531-5a2c-8de7-8edb416d124d
-- title:
--   DR: exists cell
-- statement:
--   The DR construction uses the exists cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalSystemModelExists.lean#L129-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalSystemModelExists.lean#L129-L159

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_d7.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegralFlagCellOfValuedFieldStatement
import Definitions.hex_80.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothBaseAndNormalCoordinateRingStatement
import Definitions.hex_90.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLieEmbeddingProjectiveStatement
import Definitions.hex_c6.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineRefinementLieEmbeddingStatement
import Definitions.hex_ef.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentCombinationEigenActionStatement
import Definitions.hex_24.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesAgreeOnLieEmbeddingChartStatement
import Definitions.hex_05.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDescendingLetterChainStatement
import Definitions.hex_8d.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCoverNormalProjectiveChartsStatement
import Definitions.hex_1b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartCompatibleStatement
import Definitions.hex_70.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartTransitionStatement
import Definitions.hex_64.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartFrameStatement
import Definitions.hex_c2.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartSectionStatement
import Definitions.hex_3b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartValuesStatement
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_c2.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelExists
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_8f.hex_1a.Thm_GlobalTheory_FlagEmb_CellLU_exists_cell
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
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
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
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
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.DR
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
variable {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Y : Model Xo c β} {L : FinLB Y.X} {aff : ∀ i, IsAffineOpen (L.U i)} {M : ℕ} {crd : Crd Y.t L M} {B : Type}
  {V : B → Y.X.affineOpens} {ι : B → Fin L.n} {ρ : ∀ b, Γ(Y.X, L.U (ι b)) →+* Γ(Y.X, (V b).1)}
  {α : ∀ b, c.F →+* Γ(Y.X, (V b).1)} {e : ∀ b, Vecs Dw Y.t Γ(Y.X, (V b).1)}
  {D : ∀ b, Let Dw.mult → Fin (M + 1) → Γ(Y.X, (V b).1)}

theorem GlobalTheory.FlagEmb.DR.exists_cell [IsDomain O] [Algebra O c.F] [IsFractionRing O c.F] (hβ : β = algebraMap O c.F)
    (hE : IsLieEmb Y.t L aff crd) (hF : IsFrameCover Y L aff crd V ι ρ α e D)
    {k : Type} [Field k] (f : c.F →+* k) (y : Sp k ⟶ Xo.XF c) (hy : y ≫ pullback.snd _ _ = spMap f)
    (u : Vecs Dw Y.t k) (hu : IsFrame Y.t f (y ≫ Y.j) u) :
    ∃ (b : B) (w : Pm Dw.mult) (ψ : Γ(Y.X, (V b).1) →+* k) (x : CellVar Dw.mult → k) (d : Let Dw.mult → k),
      spMap ψ ≫ (V b).2.fromSpec = y ≫ Y.j ∧ ψ.comp (α b) = f ∧
      Tri (cellVec (fun z => ψ ∘ crd (ι b) _ (ρ b) (e b z.1 z.2)) w x)
        (fun z => crd (ι b) k (ψ.comp (ρ b)) (u z.1 z.2)) d := by sorry
