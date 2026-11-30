-- Prove2me | Theorems.hex_56.hex_33.Thm_PositivityTheory_HtPt_Flagb_div_mem_of_span
-- name    : PositivityTheory.HtPt.Flagb.div_mem_of_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:25:38.981094+00:00
-- url     : https://prove2.me/theorems/5633c83d-48b6-4ea0-807a-6d4a0b624d5c
-- title:
--   Flagb: div mem of span
-- statement:
--   The Flagb construction uses the div mem of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FlagbLoc.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FlagbLoc.lean#L27-L32

import Mathlib
import Definitions.hex_cb.hex_30.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbAlg
import Definitions.hex_87.hex_4e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Flagb
open AlgebraicGeometry CategoryTheory NumberField GlobalTheory.CompanionTheory.Ar
variable {Ω L : Type} [Field Ω] [AddCommGroup L] [Module Ω L]

theorem PositivityTheory.HtPt.Flagb.div_mem_of_span (R : Subring Ω) {a c : Ω} (h : a ∈ Submodule.span R {c}) : a / c ∈ R := by sorry
