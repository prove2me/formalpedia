-- Prove2me | Theorems.hex_77.hex_34.Thm_GlobalTheory_CompanionTheory_IntClosedAway_isIntegrallyClosed_of_away
-- name    : GlobalTheory.CompanionTheory.IntClosedAway.isIntegrallyClosed_of_away
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:08:18.052843+00:00
-- url     : https://prove2.me/theorems/7734252f-e1c9-5c73-9b50-f1edcc081cc3
-- title:
--   Int Closed Away: is Integrally Closed of away
-- statement:
--   The Int Closed Away construction uses the is Integrally Closed of away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsIntegrallyClosedOfReducedQuotientLocalization.lean#L32-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsIntegrallyClosedOfReducedQuotientLocalization.lean#L32-L69

import Mathlib
import Definitions.hex_d3.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIntegrallyClosedOfReducedQuotientLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IntClosedAway
open Polynomial

theorem GlobalTheory.CompanionTheory.IntClosedAway.isIntegrallyClosed_of_away :
    ∀ (A : Type) [CommRing A] [IsDomain A] (t : A), t ≠ 0 → IsReduced (A ⧸ Ideal.span {t}) →
      IsIntegrallyClosed (Localization.Away t) → IsIntegrallyClosed A := by sorry
