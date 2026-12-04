-- Prove2me | Theorems.hex_92.hex_78.Thm_GlobalTheory_JSW_MirCinf_SecAffine_htInf_inv_eq
-- name    : GlobalTheory.JSW.MirCinf.SecAffine.htInf_inv_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:48:02.338623+00:00
-- url     : https://prove2.me/theorems/92787ec3-3ef4-591f-8226-5bb46b042203
-- title:
--   Sec Affine: ht Inf inv eq
-- statement:
--   The Sec Affine construction uses the ht Inf inv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothingAffineFamilyEqIntegralKernel.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothingAffineFamilyEqIntegralKernel.lean#L18-L21

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_7d.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandCLMInfApply
import Definitions.hex_cb.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralArchimedeanMatricesLeftMulJacobianStatement
import Definitions.hex_84.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralBoundSmoothStatement
import Definitions.hex_b1.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanRapidKernelOperatorFinsetSum
import Definitions.hex_df.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanModerateGrowthMatrixSmoothingIntegr
import Definitions.hex_91.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothingAffineFamilyEqIntegralKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf GlobalTheory.JSW.MirCinf.SecAffine
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.JSW.MirCinf.SecAffine.htInf_inv_eq (g : GL (Fin n) (Cinf E)) : htInf g⁻¹ = htInf g := by sorry
