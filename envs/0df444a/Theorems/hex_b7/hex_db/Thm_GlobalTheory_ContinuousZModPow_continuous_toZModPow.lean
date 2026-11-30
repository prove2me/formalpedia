-- Prove2me | Theorems.hex_b7.hex_db.Thm_GlobalTheory_ContinuousZModPow_continuous_toZModPow
-- name    : GlobalTheory.ContinuousZModPow.continuous_toZModPow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:38:02.139493+00:00
-- url     : https://prove2.me/theorems/b7db585e-f5dd-4e22-97a3-378f8ccc8a60
-- title:
--   Continuous ZMod Pow: continuous to ZMod Pow
-- statement:
--   The Continuous ZMod Pow construction uses the continuous to ZMod Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ContinuousToZModPow.lean#L5-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ContinuousToZModPow.lean#L5-L14

import Mathlib
import Definitions.hex_36.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousToZModPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ContinuousZModPow

theorem GlobalTheory.ContinuousZModPow.continuous_toZModPow (l : ℕ) [hl : Fact (Nat.Prime l)] (n : ℕ) :
    Continuous (⇑(PadicInt.toZModPow n) : ℤ_[l] → ZMod (l ^ n)) := by sorry
