-- Prove2me | Theorems.hex_9a.hex_ea.Thm_GlobalTheory_WeilContF_eInf_mul_pair
-- name    : GlobalTheory.WeilContF.eInf_mul_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:27:15.916511+00:00
-- url     : https://prove2.me/theorems/9aead7d3-e078-521b-b0eb-3ffe8ad71ab5
-- title:
--   Weil Cont F: e Inf mul pair
-- statement:
--   The Weil Cont F construction uses the e Inf mul pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftStandardCharacterIndefinite.lean#L137-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftStandardCharacterIndefinite.lean#L137-L138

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
open scoped Topology
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] finiteFE _root_.GlobalTheory.WeilContF.modTop topRing

theorem GlobalTheory.WeilContF.eInf_mul_pair (x : Ainf F) : eInf F * pairA F x 0 = pairA F x 0 := by sorry
