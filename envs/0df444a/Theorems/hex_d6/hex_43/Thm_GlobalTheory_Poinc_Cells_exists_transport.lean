-- Prove2me | Theorems.hex_d6.hex_43.Thm_GlobalTheory_Poinc_Cells_exists_transport
-- name    : GlobalTheory.Poinc.Cells.exists_transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:04:29.778511+00:00
-- url     : https://prove2.me/theorems/d6437363-8d77-5f47-8835-151151ab413f
-- title:
--   Cells: exists transport
-- statement:
--   The Cells construction uses the exists transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteConesSiegelLevelStructure.lean#L67-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteConesSiegelLevelStructure.lean#L67-L87

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_14.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMinimiserSystemsSmoothConeStatement
import Definitions.hex_28.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothConeInteriorDefiniteBalancedForm
import Definitions.hex_78.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteConesSiegelLevelStructure
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_13.hex_00.Thm_GlobalTheory_ArcTransport_exists_transport
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_79.hex_48.Thm_GlobalTheory_InducingAut_exists_transport
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_2c.hex_62.Thm_GlobalTheory_ModelSum_exists_transport
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_43.hex_8f.Thm_GlobalTheory_PrimeSection_exists_transport
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_28.hex_d2.Thm_GlobalTheory_ThetaSpan_exists_transport
import Theorems.hex_fb.hex_20.Thm_GlobalTheory_ThetaTranslate_exists_transport
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_08.hex_40.Thm_GlobalTheory_TripleGlueMap_exists_transport
import Theorems.hex_28.hex_66.Thm_GlobalTheory_UT_PullDescent_exists_transport
import Theorems.hex_c3.hex_40.Thm_GlobalTheory_UU_BiTransport_exists_transport
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_aa.hex_09.Thm_GlobalTheory_UnifUniq_exists_transport
import Theorems.hex_cb.hex_c5.Thm_GlobalTheory_ZH_CrdMove_exists_transport
import Theorems.hex_82.hex_d9.Thm_GlobalTheory_ZH_SecCoord_exists_transport
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_fd.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_transport
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Cells

theorem GlobalTheory.Poinc.Cells.exists_transport : ∀ (W : Matrix (Fin 8) (Fin 8) ℤ) (N : ℕ) [NeZero N] (r : ℕ)
    (μ : (Fin 8 → Fin r → ZMod N) → (Fin 8 → Fin r → ℤ)), (∀ c u i, ((μ c u i : ℤ) : ZMod N) = c u i) →
    ∀ (b : LinearMap.BilinForm ℤ (Fin r → ℤ)) (e : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)),
    (∀ c (α : Fin 8 → Fin r → ℤ), (∀ u i, ((α u i : ℤ) : ZMod N) = c u i) → qW W b (μ c) ≤ qW W b α) →
    ∃ μ' : (Fin 8 → Fin r → ZMod N) → (Fin 8 → Fin r → ℤ), (∀ c u i, ((μ' c u i : ℤ) : ZMod N) = c u i) ∧
      (∀ c (α : Fin 8 → Fin r → ℤ), (∀ u i, ((α u i : ℤ) : ZMod N) = c u i) →
        qW W (pull e.toLinearMap b) (μ' c) ≤ qW W (pull e.toLinearMap b) α) ∧
      ∀ c u, ∃ d, e (μ' c u) = μ d u := by sorry
