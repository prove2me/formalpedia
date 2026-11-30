-- Prove2me | Theorems.hex_6e.hex_56.Thm_GlobalTheory_UnitSpan_numberField_fractionRing
-- name    : GlobalTheory.UnitSpan.numberField_fractionRing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:50:14.768487+00:00
-- url     : https://prove2.me/theorems/6e561737-3b83-5f3b-9d49-3820124e0d38
-- title:
--   Unit Span: number Field fraction Ring
-- statement:
--   The Unit Span construction uses the number Field fraction Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitLogarithmSpanning.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitLogarithmSpanning.lean#L23-L28

import Mathlib
import Definitions.hex_bf.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLogSpanTraceZeroStatement
import Definitions.hex_c7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitPowerInOrderStatement
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLogarithmSpanning
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.UnitSpan

theorem GlobalTheory.UnitSpan.numberField_fractionRing (K : Type) [CommRing K] [IsDomain K] [CharZero K] [Module.Finite ℤ K] :
    NumberField (FractionRing K) := by sorry
