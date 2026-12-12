-- Prove2me | Theorems.hex_c0.hex_ff.Thm_SymBoolFunc_monotone_weight
-- name    : SymBoolFunc.monotone_weight
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:52.813826+00:00
-- url     : https://prove2.me/theorems/c0ffec5f-c011-5710-ad31-7a64c3b6cd04
-- title:
--   Lemma 7.1 (One monotone weight)
-- statement:
--   Let $n\ge1$ and $D\ge0$ be integers and let $G$ be a complex polynomial of degree at most $D$. Let $0<x_0\le n$ with $D\le x_0^2/(2n)$, and suppose $|G(x)|\le\Gamma$ for every complex $x$ with $|x|\le x_0$. Let $x(z)=n(1+z)/(1-z)$ be the Möbius coordinate and put
--   $$\mathcal W(X)=\Bigl(1+\frac{X^2}{n^2}\Bigr)^{-n/2}\max\Bigl(1,\frac X{x_0}\Bigr)^D .$$
--   Then:
--   1. for every complex $z\ne1$,
--   $$\bigl|(1-z)^nG(x(z))\bigr|\le\Gamma\,\bigl(2(1+|z|^2)\bigr)^{n/2}\,\mathcal W(|x(z)|);$$
--   2. $\mathcal W$ is nonincreasing on $[0,\infty)$;
--   3. for every real $\varrho>0$ with $\varrho\ne1$ and every $z$ with $|z|=\varrho$,
--   $$\bigl|(1-z)^nG(x(z))\bigr|\le\Gamma\,(1+\varrho)^n\max\Bigl(1,\frac{|x(-\varrho)|}{x_0}\Bigr)^D .$$
--
--   By Lemma 3.3(b), $(1-z)^n(\mathcal Bf)(x(z))$ is the generating function $\mathcal S_f(z)$ of a test $f$. The lemma therefore turns a bound for the transform $\mathcal Bf$ on a disk into a bound for $\mathcal S_f$ on circles, and with Cauchy's estimate into bounds for the coefficients of tests. It is used in the far-sector bound (Lemma 7.4), in the root count (Lemma 8.1), and in Steps 2 and 4 of Theorem 9.2.
--
--   **Formalization Note.** The weight $\mathcal W$ is `monoWeight n D x₀`, and $(2(1+|z|^2))^{n/2}$ is written as $\sqrt{2(1+|z|^2)}^{\,n}$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 7.1, Lemma 7.1 (lem:monotone-weight), equation (7.3). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/CircleWeights.lean#L211-L281

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights

namespace SymBoolFunc

open Polynomial Finset

theorem monotone_weight {n D : ℕ} (hn : 0 < n) (G : ℂ[X]) (hG : G.natDegree ≤ D) {Γ x₀ : ℝ}
    (hx₀ : 0 < x₀) (hx₀n : x₀ ≤ n) (hD : (D : ℝ) ≤ x₀ ^ 2 / (2 * n))
    (hbound : ∀ x : ℂ, ‖x‖ ≤ x₀ → ‖G.eval x‖ ≤ Γ) :
    (∀ z : ℂ, z ≠ 1 → ‖(1 - z) ^ n * G.eval (xCoord n z)‖ ≤
      Γ * Real.sqrt (2 * (1 + ‖z‖ ^ 2)) ^ n * monoWeight n D x₀ ‖xCoord n z‖) ∧
    AntitoneOn (monoWeight n D x₀) (Set.Ici 0) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ ≠ 1 → ∀ z : ℂ, ‖z‖ = ρ →
      ‖(1 - z) ^ n * G.eval (xCoord n z)‖ ≤
        Γ * (1 + ρ) ^ n * max 1 (‖xCoord n (-ρ)‖ / x₀) ^ D) := by sorry

end SymBoolFunc
