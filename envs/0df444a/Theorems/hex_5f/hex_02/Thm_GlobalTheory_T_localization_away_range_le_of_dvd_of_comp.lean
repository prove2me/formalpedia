-- Prove2me | Theorems.hex_5f.hex_02.Thm_GlobalTheory_T_localization_away_range_le_of_dvd_of_comp
-- name    : GlobalTheory.T.localization_away_range_le_of_dvd_of_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:30:58.292274+00:00
-- url     : https://prove2.me/theorems/5f02b167-6a47-550d-9520-a86fc4a4d694
-- title:
--   T: localization away range le of dvd of comp
-- statement:
--   The T construction uses the localization away range le of dvd of comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationAwayRangeLeOfDvdOfCompStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationAwayRangeLeOfDvdOfCompStatement.lean#L5-L6

import Mathlib
import Definitions.hex_a7.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationAwayRangeLeOfDvdOfComp
import Mathlib
import Definitions.hex_3f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationAwayRangeLeOfDvdOfCompStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.localization_away_range_le_of_dvd_of_comp : ∀ (R : Type) [CommRing R] (P : Type) [CommRing P] (g : R →+* P) (c c' : R), c ∣ c' → ∀ (κ : Localization.Away c →+* P) (κ' : Localization.Away c' →+* P), κ.comp (algebraMap R (Localization.Away c)) = g → κ'.comp (algebraMap R (Localization.Away c')) = g → κ.range ≤ κ'.range := by sorry
