-- Prove2me | Theorems.hex_7f.hex_c3.Thm_GlobalTheory_WeilEx_Jac_absE_det_unitary
-- name    : GlobalTheory.WeilEx.Jac.absE_det_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:38:50.524616+00:00
-- url     : https://prove2.me/theorems/7fc3c3d9-5c80-51f0-bc54-0cdd44d01859
-- title:
--   Jac: abs E det unitary
-- statement:
--   The Jac construction uses the abs E det unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsEDetUnitary.lean#L47-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsEDetUnitary.lean#L47-L75

import Mathlib
import Definitions.hex_e9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParOpApply
import Definitions.hex_5a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWittBasisCompactStabiliser
import Definitions.hex_c4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableRangeOneDetUnitElementary
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_d2.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsEDetUnitary
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory.SWLit GlobalTheory.TowU GlobalTheory.SiegelCoefTheta
open GlobalTheory.WeilEx
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
noncomputable section
open GlobalTheory GlobalTheory.WeilEx GlobalTheory.WeilEx.Jac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.WeilEx.Jac.absE_det_unitary {k : ℕ} {J : Matrix (Fin k) (Fin k) E} (hJ : J.det ≠ 0) (g : UA σ J) :
    absE F E (Matrix.GeneralLinearGroup.det (g : GL (Fin k) (AE F E))) = 1 := by sorry
