-- Prove2me | Theorems.hex_4b.hex_72.Thm_GlobalTheory_T_adapted_frame_local_determinant
-- name    : GlobalTheory.T.adapted_frame_local_determinant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:32:40.887491+00:00
-- url     : https://prove2.me/theorems/4b722209-23f1-59f0-842d-af3d2d50c9f7
-- title:
--   T: adapted frame local determinant
-- statement:
--   The T construction uses the adapted frame local determinant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedFrameLocalDeterminantStatement.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedFrameLocalDeterminantStatement.lean#L14-L25

import Mathlib
import Definitions.hex_53.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameLocalDeterminant
import Mathlib
import Definitions.hex_15.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocIdeleEqIdl
import Definitions.hex_67.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameLocalDeterminantStatement
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit
open GlobalTheory.LineFrame
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adapted_frame_local_determinant : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (d m r s i₀ i₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E m) (H : Plane E d m), B.IsGood σ → W.IsSkew σ B r s →
    ∀ (hA : H.IsAdapted σ B W W₁ i₀ i₁),
      ((GlobalTheory.JacGeom.frame H.x H.ι H.y).submatrix id (GlobalTheory.LineFrame.frameEquiv hA.rank).symm).det ≠ 0 → W₁.J.det ≠ 0 →
      ∀ (v : Pl F) (t : E →ₐ[F] Fv F v) (u : GL (Fin d) (Fv F v)) (X : Matrix (Fin 1) (Fin m ⊕ Fin 1) (Fv F v))
        (Y : Matrix (Fin m) (Fin 1) (Fv F v)),
        (u : Matrix (Fin d) (Fin d) (Fv F v)).submatrix (GlobalTheory.LineFrame.frameEquiv hA.rank) (GlobalTheory.LineFrame.frameEquiv hA.rank) =
          Matrix.fromBlocks 1 X 0 (Matrix.fromBlocks 1 Y 0 1) →
        ∃ g ∈ unip σ W H, g ∈ UAt σ W (evFin F v) ∧
          (mat g).map (piW t) = ((GlobalTheory.LineFrame.frameGL t H hA.rank * u * (GlobalTheory.LineFrame.frameGL t H hA.rank)⁻¹ :
            GL (Fin d) (Fv F v)) : Matrix (Fin d) (Fin d) (Fv F v)) := by sorry
