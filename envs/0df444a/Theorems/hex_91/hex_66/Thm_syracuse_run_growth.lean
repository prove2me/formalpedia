-- Prove2me | Theorems.hex_91.hex_66.Thm_syracuse_run_growth
-- name    : syracuse_run_growth
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-06T18:13:30.923479+00:00
-- url     : https://prove2.me/theorems/9166273a-73c4-5b70-b7b0-4bb6cabc0698
-- title:
--   Bounded-run growth bound for the $3x+k$ map
-- statement:
--   Let $k>0$ be odd and let $x_0>0$. Write $c(u)$ for the Syracuse affine constant of a word $u$ ($c([\,])=0$, $c(a{:}u)=3^{|u|}+2^{a}c(u)$). A word $w=(a_1,\dots,a_N)$ of positive integers is *realized* from $x_0$ under the generalized Syracuse map $T_k(x)=(3x+k)/2^{v_2(3x+k)}$ when, for every prefix $u$ of $w$ of length $i\ge1$,
--   $$2^{\sum u}\,y_i=3^{i}x_0+k\,c(u)$$
--   for some odd natural number $y_i$; equivalently $x_0,y_1,\dots,y_N$ is a $T_k$-orbit and $a_i=v_2(3y_{i-1}+k)$ exactly. Suppose at most $r$ letters of $w$ are $\ge2$, so $w$ consists of at most $r+1$ runs (the last possibly incomplete). With $\delta=\log_2 3$,
--   $$(\delta-1)\,N\le(\delta^{r+1}-1)\,\log_2(x_0+k).$$
--
--   Thus an orbit segment from a state of height $x_0$ that contains boundedly many runs has length $O(\log(x_0+k))$. Applied to the arcs between consecutive low states of a $3x+k$ cycle, this yields the additive area law of [the open area-law statement](https://prove2.me/theorems/d812a4b3-3ee3-52bc-a141-ebb88f03db6e) for every cycle whose low-to-low arcs have boundedly many runs.
--
--   **Formalization Note.** Proof by the recurrence $n_{j+1}\le\delta n_j+\log_2(x_0+k)$ for the number of odd steps after $j$ runs, using the run-entry valuation $v_2(X+k)=a$ and the growth of $X+k$ by at most $3/2$ per odd step.
-- source:
--   Original research, collatz-frontier project (Zinan Huang and Xiang Huang, 2026-12-06): additive area law program for generalized Syracuse cycles; T1 and T2 are elementary lemmas proved there, T3 is the open conjecture they serve.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_run_growth (k x₀ r : ℕ) (w : List ℕ) (hk : Odd k) (hx : Odd x₀)
    (hreal : ∀ i < w.length, ∃ y : ℕ, Odd y ∧
      2 ^ (w.take (i + 1)).sum * y =
        3 ^ (w.take (i + 1)).length * x₀ + k * syracuseAffineConstant (w.take (i + 1)))
    (hr : (w.filter (fun a => 2 ≤ a)).length ≤ r) :
    (Real.logb 2 3 - 1) * (w.length : ℝ) ≤
      (Real.logb 2 3 ^ (r + 1) - 1) * Real.logb 2 ((x₀ : ℝ) + k) := by
  sorry
