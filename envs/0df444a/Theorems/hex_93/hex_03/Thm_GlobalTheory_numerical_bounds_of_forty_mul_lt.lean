-- Prove2me | Theorems.hex_93.hex_03.Thm_GlobalTheory_numerical_bounds_of_forty_mul_lt
-- name    : GlobalTheory.numerical_bounds_of_forty_mul_lt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:08:23.924172+00:00
-- url     : https://prove2.me/theorems/930374ec-a1cf-45fd-bcee-45c02ffe5c55
-- title:
--   Global Theory: numerical bounds of forty mul lt
-- statement:
--   The Global Theory construction uses the numerical bounds of forty mul lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NumericalConditionsTheoremTLargePrime.lean#L6-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NumericalConditionsTheoremTLargePrime.lean#L6-L41

import Mathlib
import Definitions.hex_81.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NumericalConditionsTheoremTLargePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped PowerSeries Pointwise
open GlobalTheory

theorem GlobalTheory.numerical_bounds_of_forty_mul_lt : ∀ (l H N η r : ℕ), 2 ≤ N → 1 ≤ η → η < H → 4 * r ≤ N ^ 2 →
    40 * (H * N ^ 2 + N ^ 3) < l →
    2 * (H + η + 2 * (N - 1) * r + 1) + 2 < l ∧ 10 * H + 2 ≤ l ∧ 14 * H + (N + 2) * η < l ∧
      8 * H + 1 < l ∧ 4 * η * r + 4 < l ∧ (r + 2) * η < l + 1 := by sorry
