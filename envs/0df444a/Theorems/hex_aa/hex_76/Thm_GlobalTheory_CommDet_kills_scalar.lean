-- Prove2me | Theorems.hex_aa.hex_76.Thm_GlobalTheory_CommDet_kills_scalar
-- name    : GlobalTheory.CommDet.kills_scalar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:52:17.404653+00:00
-- url     : https://prove2.me/theorems/aa76bbdb-e7ad-4c78-a604-1fe31c202ca8
-- title:
--   Comm Det: kills scalar
-- statement:
--   The Comm Det construction uses the kills scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsStableGraphOfEqualAnnihilators.lean#L37-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsStableGraphOfEqualAnnihilators.lean#L37-L46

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

theorem GlobalTheory.CommDet.kills_scalar {U : Submodule ℂ V} (hU : U ≠ ⊥) (r : ℂ) :
    Kills (algebraMap ℂ (Module.End ℂ V) r) U ↔ r = 0 := by sorry
