-- Prove2me | Theorems.hex_ce.hex_af.Thm_GlobalTheory_BadShare_Indep_sum_char
-- name    : GlobalTheory.BadShare.Indep.sum_char
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:42:24.755648+00:00
-- url     : https://prove2.me/theorems/ceaf60bb-2a9c-4223-af8e-8393b7548c5e
-- title:
--   Indep: sum char
-- statement:
--   The Indep construction uses the sum char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WhittakerTranslatesCornerLinearIndependent.lean#L153-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WhittakerTranslatesCornerLinearIndependent.lean#L153-L175

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WhittakerTranslatesCornerLinearIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.Indep
variable {g : ℕ} [Fact g.Prime] {N : ℕ}

theorem GlobalTheory.BadShare.Indep.sum_char (ψ : AddChar (ZMod g) ℂ) (hψ : ψ ≠ 1) (d : Fin N → ZMod g) (hd : d ≠ 0) :
    ∑ v : Fin N → ZMod g, ψ (∑ c, d c * v c) = 0 := by sorry
