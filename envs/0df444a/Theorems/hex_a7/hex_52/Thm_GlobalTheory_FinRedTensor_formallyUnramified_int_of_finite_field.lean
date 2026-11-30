-- Prove2me | Theorems.hex_a7.hex_52.Thm_GlobalTheory_FinRedTensor_formallyUnramified_int_of_finite_field
-- name    : GlobalTheory.FinRedTensor.formallyUnramified_int_of_finite_field
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:17:49.445959+00:00
-- url     : https://prove2.me/theorems/a75299ee-a32a-42a1-9387-19d926f1292b
-- title:
--   Fin Red Tensor: formally Unramified int of finite field
-- statement:
--   The Fin Red Tensor construction uses the formally Unramified int of finite field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsReducedFieldTensorIntFiniteReduced.lean#L7-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsReducedFieldTensorIntFiniteReduced.lean#L7-L18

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

theorem GlobalTheory.FinRedTensor.formallyUnramified_int_of_finite_field (K : Type) [Field K] [Finite K] :
    Algebra.FormallyUnramified ℤ K := by sorry
