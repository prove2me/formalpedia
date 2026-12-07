-- Prove2me | Theorems.hex_d9.hex_46.Thm_GlobalTheory_SplitLiftCoord_exists_lift_frame
-- name    : GlobalTheory.SplitLiftCoord.exists_lift_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:47:58.343916+00:00
-- url     : https://prove2.me/theorems/d9465bfd-69b5-5df5-ae8a-5ec99f370dd8
-- title:
--   Split Lift Coord: exists lift frame
-- statement:
--   The Split Lift Coord construction uses the exists lift frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneGramRestriction.lean#L222-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneGramRestriction.lean#L222-L265

import Mathlib
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_9d.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfCartan
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaDescentIdentity
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_e6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneGramRestriction
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3c.hex_9d.Thm_GlobalTheory_Div_CoordOpp_unit_map
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
noncomputable section
open GlobalTheory GlobalTheory.SplitLiftCoord
open Matrix
open GlobalTheory.SplitGLLift GlobalTheory.KSplit GlobalTheory.JacGeom GlobalTheory.SplitUnitLift
open GlobalTheory.Div.CoordOpp (unit_map)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}

theorem GlobalTheory.SplitLiftCoord.exists_lift_frame (hcm : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) {n n₁ : ℕ} {W : Spc F E n} {W₁ : Spc F E n₁}
    {H : Plane E n n₁} {εW : F} (hermW : ∀ i j, σ (W.J j i) = algebraMap F E εW * W.J i j)
    (hJW : IsUnit (W.J.map τ).det) (hJ₁ : IsUnit (W₁.J.map τ).det) {η : E} (hη : algebraMap F E εW * η = 1)
    (hG : (frame H.x H.ι H.y)ᵀ * W.J * (frame H.x H.ι H.y).map σ = gramE W₁.J η)
    (e : Fin 1 ⊕ Fin n₁ ⊕ Fin 1 ≃ Fin n) :
    ∃ c : GL (Fin n) (Fv F v), ∀ (g : GL (Fin n) (Fv F v))
      (N : Matrix (Fin 1 ⊕ Fin n₁ ⊕ Fin 1) (Fin 1 ⊕ Fin n₁ ⊕ Fin 1) (AE F E)),
      At (evFin F v) (N - 1) → N.map (piW τ) = g.val.submatrix e e →
        (g.val.submatrix e e)ᵀ * gramE (W₁.J.map τ) (τ η) * N.map (piW (τ.comp σ)) = gramE (W₁.J.map τ) (τ η) →
        mat (liftU hcm τ W.J εW hermW hJW (c * g * c⁻¹)) * frame (incV F H.x) (incM F H.ι) (incV F H.y) =
          frame (incV F H.x) (incM F H.ι) (incV F H.y) * N := by sorry
