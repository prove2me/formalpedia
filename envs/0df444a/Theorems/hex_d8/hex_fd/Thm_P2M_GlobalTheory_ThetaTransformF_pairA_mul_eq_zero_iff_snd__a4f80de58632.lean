-- Prove2me | Theorems.hex_d8.hex_fd.Thm_P2M_GlobalTheory_ThetaTransformF_pairA_mul_eq_zero_iff_snd__a4f80de58632
-- name    : P2M_GlobalTheory_ThetaTransformF_pairA_mul_eq_zero_iff_snd__a4f80de58632
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:15:28.612668+00:00
-- url     : https://prove2.me/theorems/d8fd8e37-29fe-54ba-af5f-ae00d7880e46
-- title:
--   P2 M Global Theory Theta Transform F pair A mul eq zero iff snd  a4f80de58632: P2 M Global Theory Theta Transform F pair A mul eq zero iff snd  a4f80de58632
-- statement:
--   The P2 M Global Theory Theta Transform F pair A mul eq zero iff snd  a4f80de58632 construction uses the P2 M Global Theory Theta Transform F pair A mul eq zero iff snd  a4f80de58632 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAMulEqZeroIffSnd.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAMulEqZeroIffSnd.lean#L25-L33

import Mathlib
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_76.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAMulEqZeroIffSnd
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
noncomputable section
open GlobalTheory GlobalTheory.ThetaTransformF
open Formalism.IndefR.DatumF GlobalTheory.ThetaTransform GlobalTheory.SWQ
variable (F : Type) [Field F] [NumberField F]

theorem P2M_GlobalTheory_ThetaTransformF_pairA_mul_eq_zero_iff_snd__a4f80de58632 (a : AF F) : pairA F 0 1 * a = 0 ↔ sndA F a = 0 := by sorry

alias «GlobalTheory».«ThetaTransformF».«pairA_mul_eq_zero_iff_snd'» := P2M_GlobalTheory_ThetaTransformF_pairA_mul_eq_zero_iff_snd__a4f80de58632
