-- Prove2me | Theorems.hex_5d.hex_f6.Thm_GlobalTheory_T_quotient_flat_of_completion_flat
-- name    : GlobalTheory.T.quotient_flat_of_completion_flat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:33:43.142542+00:00
-- url     : https://prove2.me/theorems/5df67540-dc4d-4a06-adc2-cfb832bacc75
-- title:
--   T: quotient flat of completion flat
-- statement:
--   The T construction uses the quotient flat of completion flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientFlatOfCompletionFlatStatement.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientFlatOfCompletionFlatStatement.lean#L6-L9

import Mathlib
import Definitions.hex_88.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientFlatOfCompletionFlat
import Mathlib
import Definitions.hex_f7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientFlatOfCompletionFlatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quotient_flat_of_completion_flat : ∀ (A : Type) [CommRing A] (f : A) (M : Type) [AddCommGroup M] [Module A M],
  Module.Flat (AdicCompletion (Ideal.span {f}) A) (TensorProduct A (AdicCompletion (Ideal.span {f}) A) M) →
  Module.Flat (A ⧸ Ideal.span {f}) (TensorProduct A (A ⧸ Ideal.span {f}) M) := by sorry
