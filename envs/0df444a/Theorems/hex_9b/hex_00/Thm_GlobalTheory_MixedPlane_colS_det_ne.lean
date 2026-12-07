-- Prove2me | Theorems.hex_9b.hex_00.Thm_GlobalTheory_MixedPlane_colS_det_ne
-- name    : GlobalTheory.MixedPlane.colS_det_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:49:34.501801+00:00
-- url     : https://prove2.me/theorems/9b001f10-924e-5a8e-872f-76569d3a1086
-- title:
--   Mixed Plane: col S det ne
-- statement:
--   The Mixed Plane construction uses the col S det ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneRestrictionPairReal.lean#L273-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneRestrictionPairReal.lean#L273-L303

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusMulVecX
import Definitions.hex_02.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionPairReal
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
noncomputable section
open GlobalTheory GlobalTheory.MixedPlane
open Matrix
variable {K : Type} [Field K] {n m : ℕ}

theorem GlobalTheory.MixedPlane.colS_det_ne (c : K →+* K) (hc : ∀ r, c (c r) = r) {J : Matrix (Fin n) (Fin n) K}
    (hJ : ∀ i j, c (J j i) = J i j) {x y : Fin n → K} {ι : Matrix (Fin n) (Fin m) K}
    (hXX : x ⬝ᵥ J *ᵥ (fun i => c (x i)) = 0) (hYY : y ⬝ᵥ J *ᵥ (fun i => c (y i)) = 0)
    (hXY : x ⬝ᵥ J *ᵥ (fun i => c (y i)) = 1)
    (hιx : ∀ j, (fun r => ι r j) ⬝ᵥ J *ᵥ (fun i => c (x i)) = 0)
    (hιy : ∀ j, (fun r => ι r j) ⬝ᵥ J *ᵥ (fun i => c (y i)) = 0)
    (hJ₁ : (ιᵀ * J * ι.map c).det ≠ 0) (e : Fin m ⊕ Fin 2 ≃ Fin n) :
    (Matrix.of fun r k => colS x y ι (e.symm k) r).det ≠ 0 := by sorry
