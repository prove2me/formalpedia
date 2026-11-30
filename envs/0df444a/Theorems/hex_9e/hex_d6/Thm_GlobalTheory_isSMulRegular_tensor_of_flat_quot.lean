-- Prove2me | Theorems.hex_9e.hex_d6.Thm_GlobalTheory_isSMulRegular_tensor_of_flat_quot
-- name    : GlobalTheory.isSMulRegular_tensor_of_flat_quot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:29:16.136404+00:00
-- url     : https://prove2.me/theorems/9ed68772-f4d4-47dd-a845-b4d979d662a1
-- title:
--   Global Theory: is SMul Regular tensor of flat quot
-- statement:
--   The Global Theory construction uses the is SMul Regular tensor of flat quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulRegularTensorOfQuotientFlat.lean#L20-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulRegularTensorOfQuotientFlat.lean#L20-L135

import Mathlib
import Definitions.hex_e2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulRegularTensorOfQuotientFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory

theorem GlobalTheory.isSMulRegular_tensor_of_flat_quot (A : Type) [CommRing A] (f : A) (M : Type) [AddCommGroup M]
    [Module A M] (hM : IsSMulRegular M f)
    (hfl : Module.Flat (A ⧸ Ideal.span {f}) (TensorProduct A (A ⧸ Ideal.span {f}) M))
    (N : Type) [AddCommGroup N] [Module A N] (hN : IsSMulRegular N f) :
    IsSMulRegular (TensorProduct A N M) f := by sorry
