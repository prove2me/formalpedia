-- Prove2me | Theorems.hex_9a.hex_8f.Thm_UpperTheory_sum_filter_two_pow_roots_eq_zero_of_sum_eq_zero
-- name    : UpperTheory.sum_filter_two_pow_roots_eq_zero_of_sum_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:34:24.138703+00:00
-- url     : https://prove2.me/theorems/9a8f058f-3379-4400-a6a5-4ea51b80a532
-- title:
--   Upper Theory: sum filter two pow roots eq zero of sum eq zero
-- statement:
--   The Upper Theory construction uses the sum filter two pow roots eq zero of sum eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SumFilterTwoPowRootsEqZeroOfSumEqZero.lean#L4-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SumFilterTwoPowRootsEqZeroOfSumEqZero.lean#L4-L68

import Mathlib
import Definitions.hex_b7.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_ExistsPowDvdSubOfTwoPowDvdSubOne
import Definitions.hex_ad.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SumFilterTwoPowRootsEqZeroOfSumEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.sum_filter_two_pow_roots_eq_zero_of_sum_eq_zero :
    ∀ (k : Type) [Field k] (l : ℕ) [Fact l.Prime] [CharP k l], l ≠ 2 → ∀ (d e n : ℕ) (a : ℤ), 2 ≤ e → Odd a → ((l ^ d : ℕ) : ℤ) = 1 + 2 ^ e * a → ∀ (ι : Type) [Fintype ι] [DecidableEq k] (z g : ι → k), (∀ i, z i = 0 ∨ z i ^ (2 ^ n) = 1) → (∀ i, g i ^ (l ^ d) = g i) → ∑ i, z i * g i = 0 → ∑ i ∈ Finset.univ.filter (fun i => z i ^ (2 ^ e) = 1), z i * g i = 0 := by sorry
