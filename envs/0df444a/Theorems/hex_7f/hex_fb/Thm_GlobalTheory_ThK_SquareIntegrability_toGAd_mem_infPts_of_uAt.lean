-- Prove2me | Theorems.hex_7f.hex_fb.Thm_GlobalTheory_ThK_SquareIntegrability_toGAd_mem_infPts_of_uAt
-- name    : GlobalTheory.ThK.SquareIntegrability.toGAd_mem_infPts_of_uAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:15:23.695493+00:00
-- url     : https://prove2.me/theorems/7ffb70e8-9b55-57a6-99ce-026d908fea92
-- title:
--   Square Integrability: to GAd mem inf Pts of u At
-- statement:
--   The Square Integrability construction uses the to GAd mem inf Pts of u At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryToGAdInfPoints.lean#L10-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryToGAdInfPoints.lean#L10-L38

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_30.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToGAdInfPoints
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SquareIntegrability

theorem GlobalTheory.ThK.SquareIntegrability.toGAd_mem_infPts_of_uAt (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x) (d : ℕ) (W : Spc F E d) (c : E) (hc : c ≠ 0) :
    ∀ g ∈ UAt σ W (evI F), toGAd hσ W.J hc g ∈ infPts σ (c • W.J.map σ) := by sorry
