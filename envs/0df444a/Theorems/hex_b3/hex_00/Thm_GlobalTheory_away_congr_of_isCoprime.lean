-- Prove2me | Theorems.hex_b3.hex_00.Thm_GlobalTheory_away_congr_of_isCoprime
-- name    : GlobalTheory.away_congr_of_isCoprime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:13:46.47383+00:00
-- url     : https://prove2.me/theorems/b3008ac2-4d0b-4b04-9930-f0aa4230c6cc
-- title:
--   Global Theory: away congr of is Coprime
-- statement:
--   The Global Theory construction uses the away congr of is Coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AwayCongrModOfIsCoprime.lean#L3-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AwayCongrModOfIsCoprime.lean#L3-L36

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayCongrModOfIsCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem GlobalTheory.away_congr_of_isCoprime : ∀ (A C : Type) [CommRing A] [CommRing C] [Algebra A C] (f g : A), IsCoprime f g → (∀ c : C, ∃ a : A, c - algebraMap A C a ∈ Ideal.span {algebraMap A C g}) → ∀ c' : Localization.Away (algebraMap A C f), ∃ b : Localization.Away f, c' - Localization.awayMap (algebraMap A C) f b ∈ Ideal.span {Localization.awayMap (algebraMap A C) f (algebraMap A (Localization.Away f) g)} := by sorry
