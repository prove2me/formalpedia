-- Prove2me | Theorems.hex_b2.hex_8b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_half_finrank_mem_pairingValues
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.half_finrank_mem_pairingValues
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:01:19.510269+00:00
-- url     : https://prove2.me/theorems/b28b823a-9981-49cf-9133-bf94ca47892e
-- title:
--   Trace Form Dual System: half finrank mem pairing Values
-- statement:
--   The Trace Form Dual System construction uses the half finrank mem pairing Values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L311-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L311-L317

import Mathlib
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_TraceFormDualSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
variable (E : Type) [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.half_finrank_mem_pairingValues :
    ((Module.finrank ℚ E : ℝ) / 2) ∈ pairingValues (traceForm E) := by sorry
