-- Prove2me | Theorems.hex_b5.hex_0f.Thm_GlobalTheory_T_prime_mem_iff_not_unit_localization
-- name    : GlobalTheory.T.prime_mem_iff_not_unit_localization
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:41:44.237199+00:00
-- url     : https://prove2.me/theorems/b50f2959-dc4c-4be2-82d0-8a5f0ce581ae
-- title:
--   T: prime mem iff not unit localization
-- statement:
--   The T construction uses the prime mem iff not unit localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimeMemIffNotUnitLocalizationStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimeMemIffNotUnitLocalizationStatement.lean#L5-L6

import Mathlib
import Definitions.hex_81.hex_38.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeMemIffNotUnitLocalization
import Mathlib
import Definitions.hex_b2.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeMemIffNotUnitLocalizationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.prime_mem_iff_not_unit_localization : ∀ {K : Type} [Field K] (T : Subring K) (P : Ideal T) (_ : P.IsPrime) (t : T), t ∈ P ↔ ¬ ((t : K) ≠ 0 ∧ (t : K)⁻¹ ∈ (LocalSubring.ofPrime T P).toSubring) := by sorry
