-- Prove2me | Theorems.hex_9e.hex_57.Thm_GlobalTheory_CommDet_stab_drop
-- name    : GlobalTheory.CommDet.stab_drop
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:46:24.87069+00:00
-- url     : https://prove2.me/theorems/9e57bf37-6dda-4272-beb7-7ae392b2ce5d
-- title:
--   Comm Det: stab drop
-- statement:
--   The Comm Det construction uses the stab drop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsStableGraphOfEqualAnnihilators.lean#L148-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsStableGraphOfEqualAnnihilators.lean#L148-L160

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

theorem GlobalTheory.CommDet.stab_drop {C : ι → Subalgebra ℂ (Module.End ℂ V)} {v : ι} {U : Submodule ℂ V}
    {c₀ : Module.End ℂ V} (hS : Stab C U) (hC : Comm C U) (hc₀ : c₀ ∈ C v) :
    Stab (drop C v) (U.map c₀) := by sorry
