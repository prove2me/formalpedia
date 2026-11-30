-- Prove2me | Theorems.hex_4c.hex_80.Thm_GlobalTheory_isReduced_tensor_int_numberField
-- name    : GlobalTheory.isReduced_tensor_int_numberField
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:55:29.372329+00:00
-- url     : https://prove2.me/theorems/4c80150f-633e-559e-a7db-96b40647b4e6
-- title:
--   Global Theory: is Reduced tensor int number Field
-- statement:
--   The Global Theory construction uses the is Reduced tensor int number Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsReducedTensorIntNumberField.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsReducedTensorIntNumberField.lean#L9-L18

import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedNormOfReducedNorm
import Definitions.hex_39.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryConjugateLocal
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsReducedTensorIntNumberField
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
open GlobalTheory

theorem GlobalTheory.isReduced_tensor_int_numberField (F K : Type) [Field F] [NumberField F] [Field K] :
    IsReduced (K ⊗[ℤ] F) := by sorry
