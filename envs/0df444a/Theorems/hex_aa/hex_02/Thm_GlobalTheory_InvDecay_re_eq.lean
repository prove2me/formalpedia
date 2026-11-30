-- Prove2me | Theorems.hex_aa.hex_02.Thm_GlobalTheory_InvDecay_re_eq
-- name    : GlobalTheory.InvDecay.re_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:09:21.659501+00:00
-- url     : https://prove2.me/theorems/aa02830d-db7b-5460-b4b1-d710e9834537
-- title:
--   Inv Decay: re eq
-- statement:
--   The Inv Decay construction uses the re eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InverseAdelicThetaTransformRapidDecay.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InverseAdelicThetaTransformRapidDecay.lean#L25-L27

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

theorem GlobalTheory.InvDecay.re_eq (a : Ainf F) (w : InfinitePlace F) (h : w.IsReal) : re a w = (eM F a).1 ⟨w, h⟩ := by sorry
