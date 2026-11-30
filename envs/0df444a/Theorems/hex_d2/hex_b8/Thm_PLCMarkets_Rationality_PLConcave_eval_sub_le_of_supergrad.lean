-- Prove2me | Theorems.hex_d2.hex_b8.Thm_PLCMarkets_Rationality_PLConcave_eval_sub_le_of_supergrad
-- name    : PLCMarkets.Rationality.PLConcave.eval_sub_le_of_supergrad
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:07:23.313173+00:00
-- url     : https://prove2.me/theorems/d2b831fe-9127-58a6-af8f-8278a5a0ef65
-- title:
--   Supergradient inequality for piecewise-linear concave functions
-- statement:
--   **Supergradient inequality for a piecewise-linear concave function.**
--
--   Let $f:\mathbb R_{\ge0}\to\mathbb R_{\ge0}$ be piecewise linear and concave, with bounded segments of slopes $c_1\ge\dots\ge c_m$ and amounts $a_1,\dots,a_m>0$ on $[B_{k-1},B_k]$ ($B_k=a_1+\dots+a_k$), and an unbounded last segment of slope $c_\infty\le c_m$ on $[B_m,\infty)$. Fix $x\ge0$ and a real number $\mu$ such that
--
--   1. $c\le\mu$ for the slope $c$ of every piece that is not full at $x$ (every bounded segment with $x<B_k$, and the unbounded segment), and
--   2. $\mu\le c$ for the slope $c$ of every piece that is partly bought at $x$ (every bounded segment with $B_{k-1}<x$, and the unbounded segment if $B_m<x$).
--
--   Then $\mu$ is a supergradient of $f$ at $x$: for every $y\ge0$,
--   $$f(y)-f(x)\;\le\;\mu\,(y-x).$$
--
--   This is the sufficiency half of the Karush–Kuhn–Tucker conditions for a buyer with additively separable piecewise-linear concave utility: if $\mu=\lambda p_j$ for one multiplier $\lambda\ge0$ across all goods, summing the inequality shows that the bundle maximizes utility in the budget set.
-- source:
--   Vazirani–Yannakakis, Market Equilibrium under Separable, Piecewise-Linear, Concave Utilities, J. ACM 58(3) Article 10 (2011), https://doi.org/10.1145/1970392.1970394, §3.1 (p. 10:7): forced / flexible / undesirable segments and bang per buck; used in the proof of Theorem 4.1 (p. 10:9)

import Mathlib
import Definitions.hex_a0.hex_43.Def_PLCMarkets_Rationality_PLPieces

theorem PLCMarkets.Rationality.PLConcave.eval_sub_le_of_supergrad
    (f : PLCMarkets.Rationality.PLConcave) (x μ : ℝ) (hx : 0 ≤ x)
    (hup : ∀ σ, f.IsUp x σ → (f.pslope σ : ℝ) ≤ μ)
    (hdown : ∀ σ, f.IsDown x σ → μ ≤ (f.pslope σ : ℝ))
    (y : ℝ) (hy : 0 ≤ y) :
    f.eval y - f.eval x ≤ μ * (y - x) := by sorry
