-- Prove2me | Theorems.hex_66.hex_40.Thm_GlobalTheory_T_isIntegrallyClosed_of_reduced_quotient_localization
-- name    : GlobalTheory.T.isIntegrallyClosed_of_reduced_quotient_localization
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:27:41.239832+00:00
-- url     : https://prove2.me/theorems/66405a5b-6c2e-4ecd-a1cb-7bb0ec5b6151
-- title:
--   T: is Integrally Closed of reduced quotient localization
-- statement:
--   The T construction uses the is Integrally Closed of reduced quotient localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsIntegrallyClosedOfReducedQuotientLocalizationStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsIntegrallyClosedOfReducedQuotientLocalizationStatement.lean#L5-L6

import Mathlib
import Definitions.hex_d3.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIntegrallyClosedOfReducedQuotientLocalization
import Definitions.hex_05.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIntegrallyClosedOfReducedQuotientLocalizationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isIntegrallyClosed_of_reduced_quotient_localization : ∀ (A : Type) [CommRing A] [IsDomain A] (t : A), t ≠ 0 → IsReduced (A ⧸ Ideal.span {t}) → IsIntegrallyClosed (Localization.Away t) → IsIntegrallyClosed A := by sorry
