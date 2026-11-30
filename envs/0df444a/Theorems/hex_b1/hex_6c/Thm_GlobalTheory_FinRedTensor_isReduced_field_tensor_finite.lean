-- Prove2me | Theorems.hex_b1.hex_6c.Thm_GlobalTheory_FinRedTensor_isReduced_field_tensor_finite
-- name    : GlobalTheory.FinRedTensor.isReduced_field_tensor_finite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:23:06.642399+00:00
-- url     : https://prove2.me/theorems/b16c2ac2-433e-464d-af48-ca1498ff984c
-- title:
--   Fin Red Tensor: is Reduced field tensor finite
-- statement:
--   The Fin Red Tensor construction uses the is Reduced field tensor finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsReducedFieldTensorIntFiniteReduced.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsReducedFieldTensorIntFiniteReduced.lean#L33-L41

import Mathlib
import Definitions.hex_e4.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedFieldTensorIntFiniteReduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.FinRedTensor

theorem GlobalTheory.FinRedTensor.isReduced_field_tensor_finite :
    ∀ (A : Type) [CommRing A] [Finite A] [IsReduced A] (k : Type) [Field k],
      IsReduced (k ⊗[ℤ] A) := by sorry
