-- Prove2me | Theorems.hex_93.hex_ff.Thm_GlobalTheory_InvolutionTraceUnit_unit_of_not_mem
-- name    : GlobalTheory.InvolutionTraceUnit.unit_of_not_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:28:35.389272+00:00
-- url     : https://prove2.me/theorems/93ff1b58-f6fa-568c-8908-0d5ceedf43bf
-- title:
--   Involution Trace Unit: unit of not mem
-- statement:
--   The Involution Trace Unit construction uses the unit of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitLength.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitLength.lean#L71-L73

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_f1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InvolutionTraceUnit
open Polynomial IsLocalRing
variable {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O]

theorem GlobalTheory.InvolutionTraceUnit.unit_of_not_mem {a : O} (ha : a ∉ maximalIdeal O) : IsUnit a := by sorry
