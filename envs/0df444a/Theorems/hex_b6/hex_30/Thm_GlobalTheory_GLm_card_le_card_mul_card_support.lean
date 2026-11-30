-- Prove2me | Theorems.hex_b6.hex_30.Thm_GlobalTheory_GLm_card_le_card_mul_card_support
-- name    : GlobalTheory.GLm.card_le_card_mul_card_support
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:17:32.745575+00:00
-- url     : https://prove2.me/theorems/b6305074-c86c-553c-952e-e766bef68dc9
-- title:
--   GLm: card le card mul card support
-- statement:
--   The GLm construction uses the card le card mul card support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLeCardMulCardSupport.lean#L38-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLeCardMulCardSupport.lean#L38-L79

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_01.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeCardMulCardSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm

theorem GlobalTheory.GLm.card_le_card_mul_card_support :
    ∀ (C : Type) [CommGroup C] [Fintype C] (S : Finset (C →* ℂˣ)) (c : (C →* ℂˣ) → ℂ), (∃ z : C, ∑ θ ∈ S, c θ * (θ z : ℂ) ≠ 0) → Fintype.card C ≤ S.card * (Finset.univ.filter fun z : C => ∑ θ ∈ S, c θ * (θ z : ℂ) ≠ 0).card := by sorry
