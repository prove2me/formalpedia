-- Prove2me | Theorems.hex_8a.hex_df.Thm_GlobalTheory_CommDet_comm_drop
-- name    : GlobalTheory.CommDet.comm_drop
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:52:49.307131+00:00
-- url     : https://prove2.me/theorems/8adf7c52-81d4-470d-b6fe-92c53d39e196
-- title:
--   Comm Det: comm drop
-- statement:
--   The Comm Det construction uses the comm drop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsStableGraphOfEqualAnnihilators.lean#L128-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsStableGraphOfEqualAnnihilators.lean#L128-L141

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

theorem GlobalTheory.CommDet.comm_drop (C : ι → Subalgebra ℂ (Module.End ℂ V)) (v : ι) {U U' : Submodule ℂ V}
    (hc : Comm C U) (hle : U' ≤ U) : Comm (drop C v) U' := by sorry
