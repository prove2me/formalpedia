-- Prove2me | Theorems.hex_5c.hex_8a.Thm_GlobalTheory_RegSS_tensorFieldIff
-- name    : GlobalTheory.RegSS.tensorFieldIff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T07:05:18.959801+00:00
-- url     : https://prove2.me/theorems/5c8a8329-7765-4d2d-bc07-4798fe568890
-- title:
--   Reg SS: tensor Field Iff
-- statement:
--   The Reg SS construction uses the tensor Field Iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProductFieldsBaseChangeIsFieldIff.lean#L44-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProductFieldsBaseChangeIsFieldIff.lean#L44-L57

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_2c.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProductFieldsBaseChangeIsFieldIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RegSS
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS

theorem GlobalTheory.RegSS.tensorFieldIff : TensorFieldIff := by sorry
