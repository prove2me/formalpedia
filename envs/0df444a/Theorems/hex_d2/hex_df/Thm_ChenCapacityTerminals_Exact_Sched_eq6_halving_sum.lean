-- Prove2me | Theorems.hex_d2.hex_df.Thm_ChenCapacityTerminals_Exact_Sched_eq6_halving_sum
-- name    : ChenCapacityTerminals.Exact.Sched.eq6_halving_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:19:14.389581+00:00
-- url     : https://prove2.me/theorems/d2dfbb7c-e7ca-59cd-961c-e6b9ecf9997a
-- title:
--   Eq. (6): $\sum_i d_i\le 2d_0$ and $M(n/d_0+\sum_i d_i)\le 5M\sqrt n$ for $d_0=\lceil\sqrt n\rceil$
-- statement:
--   This is the size accounting behind Eq. (6) of Section 4.
--
--   Let $n\ge 1$, let $d_0=\lceil\sqrt n\rceil$, and let
--   $$d_i=\lfloor d_0/2^i\rfloor\qquad(i=0,1,\dots)$$
--   be the halved separator parameters. For every number of levels $k$ and every $M\ge 0$:
--
--   1. **Halving sum.** Since $d$ is halved, the parameters sum to at most twice the first one:
--   $$\sum_{i<k}d_i\le 2d_0 .$$
--   2. **Balance at $d_0$.** The choice $d_0=\lceil\sqrt n\rceil$ balances the two terms:
--   $$\frac n{d_0}+d_0\le 3\sqrt n .$$
--   3. **Eq. (6).** Combining the two,
--   $$M\Bigl(\frac n{d_0}+\sum_{i<k}d_i\Bigr)\le 5M\sqrt n ,$$
--   which is Eq. (6), $\widetilde O\bigl(M(n/d_0+d_0)\bigr)=\widetilde O(M\sqrt n)$, up to the logarithmic number of guesses.
--
--   **Formalization Note.** The halving uses natural-number division $d_0/2^i$; the paper's $\max\{1,\lfloor d/2\rfloor\}$ differs from it by at most one final level.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, paragraph before Eq. (6): 'Since d is halved, Σ_i d_i = O(d0) ... bounded by Õ(M(n/d0 + d0)) = Õ(M√n). (6)'.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Sched

open Finset in
theorem eq6_halving_sum (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    (((range k).sum fun i => ⌈Real.sqrt n⌉₊ / 2 ^ i : ℕ) : ℝ) ≤ 2 * ⌈Real.sqrt n⌉₊ ∧
    (n : ℝ) / ⌈Real.sqrt n⌉₊ + ⌈Real.sqrt n⌉₊ ≤ 3 * Real.sqrt n ∧
    M * ((n : ℝ) / ⌈Real.sqrt n⌉₊ + (((range k).sum fun i => ⌈Real.sqrt n⌉₊ / 2 ^ i : ℕ) : ℝ)) ≤
      5 * M * Real.sqrt n := by sorry

end ChenCapacityTerminals.Exact.Sched
