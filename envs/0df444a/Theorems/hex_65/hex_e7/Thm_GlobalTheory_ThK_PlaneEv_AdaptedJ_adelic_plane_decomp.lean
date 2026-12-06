-- Prove2me | Theorems.hex_65.hex_e7.Thm_GlobalTheory_ThK_PlaneEv_AdaptedJ_adelic_plane_decomp
-- name    : GlobalTheory.ThK.PlaneEv.AdaptedJ.adelic_plane_decomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:30:50.420249+00:00
-- url     : https://prove2.me/theorems/65e7c1c3-eadb-5521-866d-c72c60c07d16
-- title:
--   Adapted J: adelic plane decomp
-- statement:
--   The Adapted J construction uses the adelic plane decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxAdaptedPlaneEvaluation.lean#L52-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxAdaptedPlaneEvaluation.lean#L52-L67

import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
import Definitions.hex_f8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxAdaptedPlaneEvaluation
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
open GlobalTheory.ThK.PlaneEv.AdaptedJ
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.PlaneEv.AdaptedJ.adelic_plane_decomp {n d d₁ : ℕ} {ι : Matrix (Fin d) (Fin d₁) E} {x y : Fin d → E}
    {U : Matrix (Fin d) (Fin d₁) E} {s t : Fin d → E}
    (h : (1 : Matrix (Fin d) (Fin d) E) = U * ιᵀ + Matrix.vecMulVec s x + Matrix.vecMulVec t y)
    (u : Matrix (Fin n) (Fin d) (AE F E)) :
    u = (u * incM F U) * (incM F ι)ᵀ + Matrix.vecMulVec (u *ᵥ incV F s) (incV F x) +
      Matrix.vecMulVec (u *ᵥ incV F t) (incV F y) := by sorry
