-- Prove2me | Theorems.hex_99.hex_3b.Thm_GlobalTheory_StrictInterlace_Alt_interlace
-- name    : GlobalTheory.StrictInterlace.Alt.interlace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:11:53.682134+00:00
-- url     : https://prove2.me/theorems/993b8bc7-6b0d-5bd8-9df8-590d700d5005
-- title:
--   Alt: interlace
-- statement:
--   The Alt construction uses the interlace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StrictInterlaceGanGrossPrasadBigSmall.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/StrictInterlaceGanGrossPrasadBigSmall.lean#L18-L25

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_8e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StrictInterlaceGanGrossPrasadBigSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open GlobalTheory GlobalTheory.StrictInterlace

theorem GlobalTheory.StrictInterlace.Alt.interlace {x y : ℚ} {s b : List ℚ} (h : Alt x s b y) : Interlace (x :: b) s := by sorry
