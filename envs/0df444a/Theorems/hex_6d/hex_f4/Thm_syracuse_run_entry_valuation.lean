-- Prove2me | Theorems.hex_6d.hex_f4.Thm_syracuse_run_entry_valuation
-- name    : syracuse_run_entry_valuation
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:57:07.92685+00:00
-- url     : https://prove2.me/theorems/6df45966-4d68-5ac2-b7d9-043ec1ab7484
-- title:
--   Run-entry valuation for the $3x+k$ map
-- statement:
--   Let $k>0$ be odd and let $x_0>0$. Write $c(u)$ for the Syracuse affine constant of a word $u$ ($c([\,])=0$, $c(a{:}u)=3^{|u|}+2^{a}c(u)$). A word $w=(a_1,\dots,a_N)$ of positive integers is *realized* from $x_0$ under the generalized Syracuse map $T_k(x)=(3x+k)/2^{v_2(3x+k)}$ when, for every prefix $u$ of $w$ of length $i\ge1$,
--   $$2^{\sum u}\,y_i=3^{i}x_0+k\,c(u)$$
--   for some odd natural number $y_i$; equivalently $x_0,y_1,\dots,y_N$ is a $T_k$-orbit and $a_i=v_2(3y_{i-1}+k)$ exactly. Suppose the first $a-1\ge0$ letters of $w$ equal $1$ and the $a$-th letter is at least $2$ (so $x_0$ is the entry of a run of $a$ odd steps). Then
--   $$v_2(x_0+k)=a,$$
--   that is, $2^a\mid x_0+k$ and $2^{a+1}\nmid x_0+k$.
--
--   Consequence: a run of $a$ consecutive ascending odd steps can only start at a state of size at least $2^a-k$, so a run that starts at a low state $x_0\le kB$ costs $\log_2 k\ge a-\log_2(B+1)$. This is the basic local charge behind area bounds for $3x+k$ cycles.
--
--   **Formalization Note.** Realization is encoded through odd quotients at every prefix, which is equivalent to exact $2$-adic valuations.
-- source:
--   Original research, collatz-frontier project (Zinan Huang and Xiang Huang, 2026-12-06): additive area law program for generalized Syracuse cycles; T1 and T2 are elementary lemmas proved there, T3 is the open conjecture they serve.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_run_entry_valuation (k x₀ a b : ℕ) (t w : List ℕ) (hk : Odd k)
    (hreal : ∀ i < w.length, ∃ y : ℕ, Odd y ∧
      2 ^ (w.take (i + 1)).sum * y =
        3 ^ (w.take (i + 1)).length * x₀ + k * syracuseAffineConstant (w.take (i + 1)))
    (ha : 1 ≤ a) (hw : w = List.replicate (a - 1) 1 ++ b :: t) (hb : 2 ≤ b) :
    2 ^ a ∣ x₀ + k ∧ ¬ 2 ^ (a + 1) ∣ x₀ + k := by
  sorry
