-- Prove2me | Theorems.hex_4b.hex_88.Thm_Erdos1950_odd_moment_bound
-- name    : Erdos1950.odd_moment_bound
-- status  : Open
-- author  : @pets
-- created : 2026-12-07T00:11:36.719652+00:00
-- url     : https://prove2.me/theorems/4b888e49-0470-5eb4-b4f0-c434ae6ebec3
-- title:
--   Erdős (1950): moment bound restricted to odd integers
-- statement:
--   For a natural number $n$, let $r(n)$ count the representations $n=2^j+p$ with $j$ a natural number and $p$ prime. Prove that for each $k\in\mathbb{N}$ there is a constant $C_k\in\mathbb{R}$ such that, for every natural cutoff $x$,
--   $$\sum_{\substack{1\le n\le x\\ n\text{ odd}}} r(n)^k \le C_k x.$$
--   This is the odd-index restriction of Erdős's moment estimate. The statement includes $k=0$ and $x=0$. It is the remaining hypothesis in the parity reduction attached to the full moment estimate.
-- source:
--   P. Erdős, On integers of the form 2^k + p and some related problems (1950), p. 113, Theorem 2, equation (3), odd-index restriction of the sum; https://www.renyi.hu/~p_erdos/1950-07.pdf

import Mathlib
import Definitions.hex_41.hex_b5.Def_Erdos1950_Defs

namespace Erdos1950

theorem odd_moment_bound (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℕ,
      (∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % 2 ≠ 0),
        (repCount n : ℝ)^k) ≤ C * x := by sorry

end Erdos1950
