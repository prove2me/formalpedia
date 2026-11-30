-- Prove2me | Theorems.hex_4a.hex_e6.Thm_GlobalTheory_isSMulRegular_of_smul_eq_zero_imp
-- name    : GlobalTheory.isSMulRegular_of_smul_eq_zero_imp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:29:03.234714+00:00
-- url     : https://prove2.me/theorems/4ae63a65-d0f0-4bb4-91ab-c9b997e6a2f6
-- title:
--   Global Theory: is SMul Regular of smul eq zero imp
-- statement:
--   The Global Theory construction uses the is SMul Regular of smul eq zero imp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulRegularTensorOfQuotientFlat.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulRegularTensorOfQuotientFlat.lean#L6-L10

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

theorem GlobalTheory.isSMulRegular_of_smul_eq_zero_imp {A X : Type} [CommRing A] [AddCommGroup X] [Module A X]
    (f : A) (h : ∀ x : X, f • x = 0 → x = 0) : IsSMulRegular X f := by sorry
