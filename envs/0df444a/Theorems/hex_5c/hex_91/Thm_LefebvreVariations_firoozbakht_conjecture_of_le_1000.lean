-- Prove2me | Theorems.hex_5c.hex_91.Thm_LefebvreVariations_firoozbakht_conjecture_of_le_1000
-- name    : LefebvreVariations.firoozbakht_conjecture_of_le_1000
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:17:16.357929+00:00
-- url     : https://prove2.me/theorems/5c9125ec-86f6-5cdb-baa8-0872c54f6e89
-- title:
--   Lefebvre's variations, No. 286 — on a theme by Firoozbakht: Firoozbakht's inequality holds for the first 1001 primes
-- statement:
--   Let $p_0=2,p_1=3,p_2=5,\dots$ be the primes in increasing order. For every $0\le n\le 1000$,
--   $$ p_{n+1}^{1/(n+2)} < p_n^{1/(n+1)} . $$
--
--   This is Firoozbakht's conjecture (the sequence $p_n^{1/n}$ is strictly decreasing) restricted to its first thousand terms. Equivalently, $p_{n+1}^{\,n+1}<p_n^{\,n+2}$, an exact integer inequality that was checked for all $n\le 2000$. The conjecture is stronger than Cramér-type gap bounds and has been tested numerically to enormous heights.
--
--   **Formalization Note** The indexing is that of `Nat.nth Nat.Prime`, which starts at $n=0$ with $p_0=2$, exactly as in the parent `firoozbakht_conjecture`; the real exponents are $(n+2)^{-1}$ and $(n+1)^{-1}$ with $n$ cast to `ℝ`, so there is no division by zero. The only addition to the parent is the hypothesis `n ≤ 1000`.
--
--   **Why this is a variation.** A variation of the open platform problem firoozbakht_conjecture, played at its first finite range n <= 1000 in the parent's own formulation (Nat.nth Nat.Prime with real exponents). It is an exact finite check (p_{n+1}^{n+1} < p_n^{n+2}) that any proof or counterexample search must at least include; no formal link to the parent is claimed beyond adding the hypothesis n <= 1000.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   F. Firoozbakht, conjecture on prime gaps (1982) as cited on the platform parent firoozbakht_conjecture; the numerical verification to large heights (about 4e18, via maximal-gap searches) is cited from memory and not re-checked. The range n <= 1000 was verified directly in Python with exact integer arithmetic (p_{n+1}^{n+1} < p_n^{n+2}), also for n <= 2000.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations
theorem firoozbakht_conjecture_of_le_1000 (n : ℕ) (hn : n ≤ 1000) :
    (Nat.nth Nat.Prime (n + 1) : ℝ) ^ ((n + 2 : ℝ)⁻¹) <
    (Nat.nth Nat.Prime n : ℝ) ^ ((n + 1 : ℝ)⁻¹) := by sorry
end LefebvreVariations
