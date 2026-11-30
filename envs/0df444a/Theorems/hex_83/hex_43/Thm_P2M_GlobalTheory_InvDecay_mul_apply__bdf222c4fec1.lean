-- Prove2me | Theorems.hex_83.hex_43.Thm_P2M_GlobalTheory_InvDecay_mul_apply__bdf222c4fec1
-- name    : P2M_GlobalTheory_InvDecay_mul_apply__bdf222c4fec1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:11:39.669133+00:00
-- url     : https://prove2.me/theorems/8343e5e7-0cae-5321-80ea-6a2a861facbb
-- title:
--   P2 M Global Theory Inv Decay mul apply  bdf222c4fec1: P2 M Global Theory Inv Decay mul apply  bdf222c4fec1
-- statement:
--   The P2 M Global Theory Inv Decay mul apply  bdf222c4fec1 construction uses the P2 M Global Theory Inv Decay mul apply  bdf222c4fec1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InverseAdelicThetaTransformRapidDecay.lean#L60-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InverseAdelicThetaTransformRapidDecay.lean#L60-L60

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_f6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrandPeriodic
import Definitions.hex_0c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseAdelicThetaTransformRapidDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.ThetaTransform
open scoped Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.InvDecay
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_InvDecay_mul_apply__bdf222c4fec1 (a b : Ainf F) (w : InfinitePlace F) : (a * b) w = a w * b w := by sorry

alias «GlobalTheory».«InvDecay».«mul_apply'» := P2M_GlobalTheory_InvDecay_mul_apply__bdf222c4fec1
