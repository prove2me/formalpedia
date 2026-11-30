-- Prove2me | Theorems.hex_d8.hex_67.Thm_GlobalTheory_absIntClosed_localization_and_quotient
-- name    : GlobalTheory.absIntClosed_localization_and_quotient
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:44:32.017826+00:00
-- url     : https://prove2.me/theorems/d86782b7-f08d-42a0-b329-9ce6bb4eb597
-- title:
--   Global Theory: abs Int Closed localization and quotient
-- statement:
--   The Global Theory construction uses the abs Int Closed localization and quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsIntClosedLocalizationAndQuotient.lean#L8-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsIntClosedLocalizationAndQuotient.lean#L8-L38

import Mathlib
import Definitions.hex_8c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsIntClosedLocalizationAndQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
open Polynomial

theorem GlobalTheory.absIntClosed_localization_and_quotient : ∀ (T : Type) [CommRing T], (IsDomain T ∧ ∀ f : Polynomial T, f.Monic → 0 < f.natDegree → ∃ x : T, f.eval x = 0) → (∀ (M : Submonoid T), 0 ∉ M → (IsDomain (Localization M) ∧ ∀ f : Polynomial (Localization M), f.Monic → 0 < f.natDegree → ∃ x : (Localization M), f.eval x = 0)) ∧ (∀ (p : Ideal T), p.IsPrime → (IsDomain (T ⧸ p) ∧ ∀ f : Polynomial (T ⧸ p), f.Monic → 0 < f.natDegree → ∃ x : (T ⧸ p), f.eval x = 0)) := by sorry
