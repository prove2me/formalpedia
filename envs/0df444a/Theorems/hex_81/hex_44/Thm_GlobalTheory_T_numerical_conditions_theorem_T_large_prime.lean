-- Prove2me | Theorems.hex_81.hex_44.Thm_GlobalTheory_T_numerical_conditions_theorem_T_large_prime
-- name    : GlobalTheory.T.numerical_conditions_theorem_T_large_prime
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T17:35:51.038738+00:00
-- url     : https://prove2.me/theorems/81442020-2611-4a30-aada-73d33bcabfee
-- title:
--   T: numerical conditions theorem T large prime
-- statement:
--   The T construction uses the numerical conditions theorem T large prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NumericalConditionsTheoremTLargePrimeStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NumericalConditionsTheoremTLargePrimeStatement.lean#L5-L6

import Mathlib
import Definitions.hex_81.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NumericalConditionsTheoremTLargePrime
import Definitions.hex_0a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NumericalConditionsTheoremTLargePrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped PowerSeries Pointwise
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.numerical_conditions_theorem_T_large_prime : ∀ (l H N η r : ℕ), 2 ≤ N → 1 ≤ η → η < H → 4 * r ≤ N ^ 2 → 40 * (H * N ^ 2 + N ^ 3) < l → 2 * (H + η + 2 * (N - 1) * r + 1) + 2 < l ∧ 10 * H + 2 ≤ l ∧ 14 * H + (N + 2) * η < l ∧ 8 * H + 1 < l ∧ 4 * η * r + 4 < l ∧ (r + 2) * η < l + 1 := by sorry
