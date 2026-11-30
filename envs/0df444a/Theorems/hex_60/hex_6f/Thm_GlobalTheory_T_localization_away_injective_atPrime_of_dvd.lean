-- Prove2me | Theorems.hex_60.hex_6f.Thm_GlobalTheory_T_localization_away_injective_atPrime_of_dvd
-- name    : GlobalTheory.T.localization_away_injective_atPrime_of_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:31:04.811861+00:00
-- url     : https://prove2.me/theorems/606f9854-14da-45c6-b357-b155aa840db8
-- title:
--   T: localization away injective at Prime of dvd
-- statement:
--   The T construction uses the localization away injective at Prime of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationAwayInjectiveAtPrimeOfDvdStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationAwayInjectiveAtPrimeOfDvdStatement.lean#L5-L6

import Mathlib
import Definitions.hex_06.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationAwayInjectiveAtPrimeOfDvd
import Mathlib
import Definitions.hex_c4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationAwayInjectiveAtPrimeOfDvdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.localization_away_injective_atPrime_of_dvd : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (𝔭 : Ideal R) [𝔭.IsPrime], ∃ t ∉ 𝔭, ∀ (c : R), t ∣ c → ∀ κ : Localization.Away c →+* Localization.AtPrime 𝔭, κ.comp (algebraMap R (Localization.Away c)) = algebraMap R (Localization.AtPrime 𝔭) → Function.Injective κ := by sorry
