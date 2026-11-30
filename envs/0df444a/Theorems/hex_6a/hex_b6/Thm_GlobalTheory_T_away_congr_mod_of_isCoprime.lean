-- Prove2me | Theorems.hex_6a.hex_b6.Thm_GlobalTheory_T_away_congr_mod_of_isCoprime
-- name    : GlobalTheory.T.away_congr_mod_of_isCoprime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:14:35.014526+00:00
-- url     : https://prove2.me/theorems/6ab67b79-144b-4937-b36d-a7ba1637cd9b
-- title:
--   T: away congr mod of is Coprime
-- statement:
--   The T construction uses the away congr mod of is Coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AwayCongrModOfIsCoprimeStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AwayCongrModOfIsCoprimeStatement.lean#L5-L6

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayCongrModOfIsCoprime
import Mathlib
import Definitions.hex_c8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayCongrModOfIsCoprimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.away_congr_mod_of_isCoprime : ∀ (A C : Type) [CommRing A] [CommRing C] [Algebra A C] (f g : A), IsCoprime f g → (∀ c : C, ∃ a : A, c - algebraMap A C a ∈ Ideal.span {algebraMap A C g}) → ∀ c' : Localization.Away (algebraMap A C f), ∃ b : Localization.Away f, c' - Localization.awayMap (algebraMap A C) f b ∈ Ideal.span {Localization.awayMap (algebraMap A C) f (algebraMap A (Localization.Away f) g)} := by sorry
