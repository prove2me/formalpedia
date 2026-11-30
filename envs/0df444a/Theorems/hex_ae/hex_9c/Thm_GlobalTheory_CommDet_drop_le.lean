-- Prove2me | Theorems.hex_ae.hex_9c.Thm_GlobalTheory_CommDet_drop_le
-- name    : GlobalTheory.CommDet.drop_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:52:05.193372+00:00
-- url     : https://prove2.me/theorems/ae9c2e82-fa46-5548-bb3b-69384c880405
-- title:
--   Comm Det: drop le
-- statement:
--   The Comm Det construction uses the drop le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsStableGraphOfEqualAnnihilators.lean#L112-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsStableGraphOfEqualAnnihilators.lean#L112-L116

import Mathlib
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsStableGraphOfEqualAnnihilators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.CommDet
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type}

theorem GlobalTheory.CommDet.drop_le (C : ι → Subalgebra ℂ (Module.End ℂ V)) (v w : ι) : drop C v w ≤ C w := by sorry
