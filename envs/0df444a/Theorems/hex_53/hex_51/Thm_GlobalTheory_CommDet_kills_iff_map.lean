-- Prove2me | Theorems.hex_53.hex_51.Thm_GlobalTheory_CommDet_kills_iff_map
-- name    : GlobalTheory.CommDet.kills_iff_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:52:16.45367+00:00
-- url     : https://prove2.me/theorems/5351137f-b27a-47d2-9663-1d311d87142f
-- title:
--   Comm Det: kills iff map
-- statement:
--   The Comm Det construction uses the kills iff map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsStableGraphOfEqualAnnihilators.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsStableGraphOfEqualAnnihilators.lean#L25-L35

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

theorem GlobalTheory.CommDet.kills_iff_map (c : Module.End ℂ V) (U : Submodule ℂ V) :
    Kills c U ↔ U.map c = ⊥ := by sorry
