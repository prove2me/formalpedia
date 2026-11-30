-- Prove2me | Theorems.hex_a9.hex_ec.Thm_GlobalTheory_isReduced_quotient_of_artinian_of_maximal_le
-- name    : GlobalTheory.isReduced_quotient_of_artinian_of_maximal_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:03:04.176784+00:00
-- url     : https://prove2.me/theorems/a9ec1e8b-a778-4f2a-bbbc-cc71e9dd6f5a
-- title:
--   Global Theory: is Reduced quotient of artinian of maximal le
-- statement:
--   The Global Theory construction uses the is Reduced quotient of artinian of maximal le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsReducedQuotientOfArtinianOfMaximalLe.lean#L30-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsReducedQuotientOfArtinianOfMaximalLe.lean#L30-L77

import Mathlib
import Definitions.hex_d8.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsReducedQuotientOfArtinianOfMaximalLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open scoped BigOperators

theorem GlobalTheory.isReduced_quotient_of_artinian_of_maximal_le (A : Type) [CommRing A] (I : Ideal A)
    (hart : IsArtinianRing (A ⧸ I))
    (h : ∀ m : Ideal A, m.IsMaximal → I ≤ m → m ≤ I ⊔ m ^ 2) : IsReduced (A ⧸ I) := by sorry
