-- Prove2me | Theorems.hex_73.hex_0a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RelativeDifferentValues_hostNumbers_example
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues.hostNumbers_example
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:01:55.305912+00:00
-- url     : https://prove2.me/theorems/730af2a4-fdb9-441a-b64a-c05e89a52a69
-- title:
--   Relative Different Values: host Numbers example
-- statement:
--   The Relative Different Values construction uses the host Numbers example property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/RelativeDifferentValues.lean#L110-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/RelativeDifferentValues.lean#L110-L112

import Mathlib
import Definitions.hex_c9.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_RelativeDifferentValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues

theorem GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues.hostNumbers_example : HostNumbers 2 11 7 := by sorry
