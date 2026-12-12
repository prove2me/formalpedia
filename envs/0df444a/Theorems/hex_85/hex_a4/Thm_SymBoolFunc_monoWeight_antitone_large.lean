-- Prove2me | Theorems.hex_85.hex_a4.Thm_SymBoolFunc_monoWeight_antitone_large
-- name    : SymBoolFunc.monoWeight_antitone_large
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:52.357412+00:00
-- url     : https://prove2.me/theorems/85a4363e-884e-5042-a6a9-8ebd4640452d
-- title:
--   Lemma 7.1 (One monotone weight): $\mathcal W$ is nonincreasing on $[x_0,\infty)$
-- statement:
--   Let $n\ge1$ and $D\ge0$ be integers, and let $x_0$ be real with $0<x_0\le n$ and $D\le x_0^2/(2n)$. Define
--   $$\mathcal W(X)=\Bigl(1+\frac{X^2}{n^2}\Bigr)^{-n/2}\max\Bigl(1,\frac X{x_0}\Bigr)^{D}.$$
--   Then for all reals $X,Y$ with $x_0\le X\le Y$,
--   $$\mathcal W(Y)\;\le\;\mathcal W(X).$$
--
--   This is the monotonicity of the weight (7.3) in Lemma 7.1 on the range $X\ge x_0$ (on $[0,x_0]$ the weight is $(1+X^2/n^2)^{-n/2}$, which is clearly nonincreasing). It is used to bound transforms on circles in Lemma 7.4 (Far sector), Lemma 8.1 (Root count) and Theorem 9.2.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 7.1, Lemma 7.1 (lem:monotone-weight), monotonicity of $\mathcal W$. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/CircleWeights.lean#L126-L188

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights

namespace SymBoolFunc

open Polynomial Finset

theorem monoWeight_antitone_large {n D : ℕ} (hn : 0 < n) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hx₀n : x₀ ≤ n) (hD : (D : ℝ) ≤ x₀ ^ 2 / (2 * n)) {X Y : ℝ} (hX : x₀ ≤ X) (hXY : X ≤ Y) :
    monoWeight n D x₀ Y ≤ monoWeight n D x₀ X := by sorry

end SymBoolFunc
