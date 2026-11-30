-- Prove2me | Theorems.hex_98.hex_31.Thm_GlobalTheory_SpreadOut_exists_num_den
-- name    : GlobalTheory.SpreadOut.exists_num_den
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:03:28.088885+00:00
-- url     : https://prove2.me/theorems/9831b141-455f-4568-a5ba-f188c51c70ad
-- title:
--   Spread Out: exists num den
-- statement:
--   The Spread Out construction uses the exists num den property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNumDen.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNumDen.lean#L7-L11

import Mathlib
import Definitions.hex_d2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumDen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
open GlobalTheory.SpreadOut

theorem GlobalTheory.SpreadOut.exists_num_den {T : Type} [CommRing T] (p : Ideal T) [p.IsPrime]
    (y : Localization.AtPrime p) :
    ∃ a s : T, s ∉ p ∧ algebraMap T _ s * y = algebraMap T _ a := by sorry
