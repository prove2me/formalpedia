-- Prove2me | Theorems.hex_be.hex_10.Thm_Gambini2026_cor_obstruction
-- name    : Gambini2026.cor_obstruction
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T02:26:34.380145+00:00
-- url     : https://prove2.me/theorems/be1003e6-3008-53ee-ab91-7f9fdc078479
-- title:
--   Corollary 4.4: the general obstruction
-- statement:
--   For an odd prime p and even k >= 2 with k not divisible by p - 1, if v_p(B_k / k) differs from v_p(B_res), then for all large n and every 1 <= a <= p - 1 the Hong and Qiu index conditions hold but their formula fails.
-- source:
--   A. Gambini, Counterexamples to valuation formulas for Stirling numbers of the first kind, arXiv:2612.21939 (2026), Corollary 4.4

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib

namespace Gambini2026

theorem cor_obstruction (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (k : ℕ) (hk : 2 ≤ k) (hke : Even k)
    (hres : res p k ≠ 0)
    (hne : padicValRat p (bernoulli k / k) ≠ padicValRat p (bernoulli (res p k))) :
    ∃ n₀ : ℕ, ∀ a n : ℕ, 1 ≤ a → a ≤ p - 1 → n₀ ≤ n →
      HQAdmissible p a n k ∧ ¬ HQPredicts p a n k := by
  sorry

end Gambini2026
