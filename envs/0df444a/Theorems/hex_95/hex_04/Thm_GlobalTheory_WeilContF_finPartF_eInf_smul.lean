-- Prove2me | Theorems.hex_95.hex_04.Thm_GlobalTheory_WeilContF_finPartF_eInf_smul
-- name    : GlobalTheory.WeilContF.finPartF_eInf_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:25:49.747305+00:00
-- url     : https://prove2.me/theorems/9504209e-be2d-53d5-b2bd-ff0adbb4ba27
-- title:
--   Weil Cont F: fin Part F e Inf smul
-- statement:
--   The Weil Cont F construction uses the fin Part F e Inf smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftStandardCharacterIndefinite.lean#L91-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftStandardCharacterIndefinite.lean#L91-L97

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_f0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftStandardCharacterIndefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.WeilContF
open Formalism.IndefR.DatumF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.WeilContF.finPartF_eInf_smul (z : AEF F E) : finPartF F E (eInf F • z) = 0 := by sorry
