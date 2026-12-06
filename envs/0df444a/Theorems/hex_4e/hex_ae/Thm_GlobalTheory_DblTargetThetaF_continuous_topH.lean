-- Prove2me | Theorems.hex_4e.hex_ae.Thm_GlobalTheory_DblTargetThetaF_continuous_topH
-- name    : GlobalTheory.DblTargetThetaF.continuous_topH
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:28:41.411142+00:00
-- url     : https://prove2.me/theorems/4eaecde1-3524-5c5e-b6bf-5e5954b7c67b
-- title:
--   Dbl Target Theta F: continuous top H
-- statement:
--   The Dbl Target Theta F construction uses the continuous top H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsThetaFunctionDoublingThetaTensorCM.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsThetaFunctionDoublingThetaTensorCM.lean#L31-L32

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeltaTApply
import Definitions.hex_0b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_da.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaFunctionDoublingThetaTensorCM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix ComplexConjugate
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.DblTargetThetaF
open GlobalTheory.DblTargetDelta GlobalTheory.WeilSchrodinger.DblTargetF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.DblTargetThetaF.continuous_topH (nS nT : ℕ) : Continuous (topH F E nS nT) := by sorry
