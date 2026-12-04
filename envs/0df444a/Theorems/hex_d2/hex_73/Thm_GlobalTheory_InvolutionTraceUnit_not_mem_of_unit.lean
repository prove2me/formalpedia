-- Prove2me | Theorems.hex_d2.hex_73.Thm_GlobalTheory_InvolutionTraceUnit_not_mem_of_unit
-- name    : GlobalTheory.InvolutionTraceUnit.not_mem_of_unit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:30:41.680336+00:00
-- url     : https://prove2.me/theorems/d273b8a4-9cea-5027-aca8-2e32aec6f9b0
-- title:
--   Involution Trace Unit: not mem of unit
-- statement:
--   The Involution Trace Unit construction uses the not mem of unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitLength.lean#L75-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitLength.lean#L75-L77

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

theorem GlobalTheory.InvolutionTraceUnit.not_mem_of_unit {a : O} (ha : IsUnit a) : a ∉ maximalIdeal O := by sorry
