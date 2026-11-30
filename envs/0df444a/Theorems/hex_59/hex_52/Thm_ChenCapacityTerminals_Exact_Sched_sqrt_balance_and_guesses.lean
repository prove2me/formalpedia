-- Prove2me | Theorems.hex_59.hex_52.Thm_ChenCapacityTerminals_Exact_Sched_sqrt_balance_and_guesses
-- name    : ChenCapacityTerminals.Exact.Sched.sqrt_balance_and_guesses
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:14:44.992558+00:00
-- url     : https://prove2.me/theorems/59525bfb-5763-4cbc-9190-8d616f89d0df
-- title:
--   Eq. (6): $n/\lceil\sqrt n\rceil+\lceil\sqrt n\rceil\le3\sqrt n$ and $\lceil\log_2C\rceil+1$ dyadic guesses
-- statement:
--   These are two counting facts in the proof of Theorem 1.1 that give the bound $\widetilde O(M(n/d_0+d_0))=\widetilde O(M\sqrt n)$ of Eq. (6).
--
--   1. **Square-root balance.** For $n\ge1$ and $d_0=\lceil\sqrt n\rceil$,
--   $$\frac n{d_0}+d_0\le 3\sqrt n .$$
--   The first-stage full-graph probes cost $\widetilde O(Mn/d_0)$ and the later batches $\widetilde O(Md_0)$, so the total is $\widetilde O(M\sqrt n)$.
--   2. **Number of guesses.** For a total positive capacity $C\ge1$, let $\ell=\lceil\log_2C\rceil$. The schedule tries the powers of two $1,2,\dots$ up to the first one at least $C$, which is $2^\ell$:
--   $$C\le 2^{\ell}\qquad\text{and}\qquad \ell=0\ \text{or}\ 2^{\ell-1}<C .$$
--   So there are $\ell+1=O(\log n)$ guesses when $C$ is polynomially bounded.
--
--   In the paper: "try all integral powers of two $L$ starting at one and ending at the first power at least the total positive capacity", "Let $d_0=\lceil\sqrt n\rceil$ … there are $O(\log n)$ guesses. The total fixed-pair instance size and additional work are bounded by $\widetilde O(M(n/d_0+d_0))=\widetilde O(M\sqrt n)$."
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, 'The schedule' ('try all integral powers of two L starting at one and ending at the first power at least the total positive capacity') and proof of Theorem 1.1, Eq. (6): Õ(M(n/d0 + d0)) = Õ(M√n), d0 = ⌈√n⌉.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Sched

theorem sqrt_balance_and_guesses (n : ℕ) (hn : 1 ≤ n) :
    -- with d₀ = ⌈√n⌉ the two stages of Eq. (6) balance: n/d₀ + d₀ ≤ 3√n
    (n : ℝ) / ⌈Real.sqrt n⌉₊ + ⌈Real.sqrt n⌉₊ ≤ 3 * Real.sqrt n ∧
    -- the dyadic guesses L = 1, 2, 4, ... up to the first power ≥ C number ⌈log₂ C⌉ + 1
    (∀ C : ℕ, 1 ≤ C → C ≤ 2 ^ Nat.clog 2 C ∧ (Nat.clog 2 C = 0 ∨ 2 ^ (Nat.clog 2 C - 1) < C)) := by sorry

end ChenCapacityTerminals.Exact.Sched
