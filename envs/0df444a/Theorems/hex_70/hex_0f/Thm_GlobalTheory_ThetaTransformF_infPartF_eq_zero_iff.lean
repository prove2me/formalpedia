-- Prove2me | Theorems.hex_70.hex_0f.Thm_GlobalTheory_ThetaTransformF_infPartF_eq_zero_iff
-- name    : GlobalTheory.ThetaTransformF.infPartF_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:02:33.732698+00:00
-- url     : https://prove2.me/theorems/700f33c9-f086-5d51-a74b-dca9235468c1
-- title:
--   Theta Transform F: inf Part F eq zero iff
-- statement:
--   The Theta Transform F construction uses the inf Part F eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAMulEqZeroIffSnd.lean#L116-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAMulEqZeroIffSnd.lean#L116-L119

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
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E}

theorem GlobalTheory.ThetaTransformF.infPartF_eq_zero_iff (z : AF F ⊗[F] E) : infPartF F E z = 0 ↔ pairA F 1 0 • z = 0 := by sorry
