-- Prove2me | Theorems.hex_d2.hex_4f.Thm_GlobalTheory_ThK_InfBUnip_locOpInf_rho_add
-- name    : GlobalTheory.ThK.InfBUnip.locOpInf_rho_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T12:19:27.117338+00:00
-- url     : https://prove2.me/theorems/d24f18bf-e45e-5134-8ee2-e02aced4cc49
-- title:
--   Inf BUnip: loc Op Inf rho add
-- statement:
--   The Inf BUnip construction uses the loc Op Inf rho add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTripleLocalPartCaseBSecond.lean#L59-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTripleLocalPartCaseBSecond.lean#L59-L70

import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_c8.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalEigenTripleStatement
import Definitions.hex_f4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFixingVectorPreserves
import Definitions.hex_df.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TmulSumEqZeroOfPureTensorFunctionZero
import Definitions.hex_37.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionUnitaryCompact
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTripleLocalPartCaseBSecond
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.InfBUnip
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.InfBUnip.locOpInf_rho_add {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) {ψ : AddChar (AF F) ℂ}
    (hψ : IsStd ψ) {w : Fin d → E} (hw : form σ W.J w w = 0) (p p' : Fin n → AE F E) (f : SInf F (Fin n × Fin d)) :
    locOpInf (M.co.rho ψ (partInf F (Matrix.vecMulVec (p + p') (incV F w)))) f =
      locOpInf (M.co.rho ψ (partInf F (Matrix.vecMulVec p (incV F w))))
        (locOpInf (M.co.rho ψ (partInf F (Matrix.vecMulVec p' (incV F w)))) f) := by sorry
