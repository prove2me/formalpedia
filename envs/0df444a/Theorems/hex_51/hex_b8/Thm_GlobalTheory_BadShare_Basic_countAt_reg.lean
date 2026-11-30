-- Prove2me | Theorems.hex_51.hex_b8.Thm_GlobalTheory_BadShare_Basic_countAt_reg
-- name    : GlobalTheory.BadShare.Basic.countAt_reg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T11:56:26.602097+00:00
-- url     : https://prove2.me/theorems/51b80789-2041-4679-8d49-6909705e45bc
-- title:
--   Basic: count At reg
-- statement:
--   The Basic construction uses the count At reg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StandardFiveNontrivial.lean#L473-L479
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StandardFiveNontrivial.lean#L473-L479

import Mathlib
import Definitions.hex_d2.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SamePartIffOfNeZero
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical
open GlobalTheory GlobalTheory.BadShare
variable (g : ℕ) [Fact g.Prime] (N : ℕ)
variable {g N}
open GlobalTheory.BadShare.Basic

theorem GlobalTheory.BadShare.Basic.countAt_reg {g₁ g₂ N : ℕ} [Fact g₁.Prime] [Fact g₂.Prime] {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] :
    CountAt (regFn ((ι₁ → GG g₁ N) × (ι₂ → GG g₂ N))) 0 := by sorry
