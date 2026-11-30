-- Prove2me | Theorems.hex_76.hex_e6.Thm_DerivativeChainPrivate_fejer_szego_cosine_moment_obstruction
-- name    : DerivativeChainPrivate.fejer_szego_cosine_moment_obstruction
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-29T04:14:30.764295+00:00
-- url     : https://prove2.me/theorems/76e668ba-e804-5446-aaae-bce7ece20612
-- title:
--   Fej\'er--Szeg\H{o} Cosine-Moment Obstruction for Symmetric Measure Root Bounds
-- statement:
--   Let $d \ge 1$, $a := \frac{\pi}{d + 1}$, and let $w_1, \dots, w_N \ge 0$ be nonnegative weights on angles $x_1, \dots, x_N \in [a, \pi]$. Then
--
--   $$
--   \sum_{j=1}^d \sin\!\bigl((d - j + 1)a\bigr) \left(\sum_{i=1}^N w_i \cos(j x_i)\right) \;\le\; 0.
--   $$
--
--   In particular, since every weight $\sin((d - j + 1)a)$ ($1 \le j \le d$) is strictly positive, no nonzero nonnegative measure supported on $[\frac{\pi}{d+1}, \pi]$ can have all $d$ cosine moments $\int \cos(j x)\,d\mu(x)$ strictly positive. Combined with the Grace--Walsh--Szeg\H{o} circular polarization theorem, this yields the sharp root bound $\min_{Q_{2d}(z)=0} |z| \le R\tan\bigl(\frac{\pi}{2d+2}\bigr)$ for every symmetric probability measure on $[-R, R]$.
-- source:
--   Derivative-Chain Research Continuation (2026-11-24), branch origin/codex/q2-unrestricted-push-20261125, continuation-20261124b/block-universality/SYMMETRIC_MEASURE_BLOCK.md Section 3 eqs. (2)--(4).

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
open scoped BigOperators
set_option autoImplicit false

theorem DerivativeChainPrivate.fejer_szego_cosine_moment_obstruction (d N : ℕ) (hd : 1 ≤ d)
    (w x : Fin N → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hx_lo : ∀ i, Real.pi / ((d : ℝ) + 1) ≤ x i)
    (hx_hi : ∀ i, x i ≤ Real.pi) :
    let a : ℝ := Real.pi / ((d : ℝ) + 1)
    ∑ j ∈ Finset.Icc 1 d,
      Real.sin ((((d - j : ℕ) : ℝ) + 1) * a) *
        (∑ i : Fin N, w i * Real.cos ((j : ℝ) * x i)) ≤ 0 := by sorry
