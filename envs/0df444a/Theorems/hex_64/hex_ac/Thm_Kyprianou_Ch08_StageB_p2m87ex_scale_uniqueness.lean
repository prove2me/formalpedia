-- Prove2me | Theorems.hex_64.hex_ac.Thm_Kyprianou_Ch08_StageB_p2m87ex_scale_uniqueness
-- name    : Kyprianou.Ch08.StageB.p2m87ex_scale_uniqueness
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-01T10:46:12.031466+00:00
-- url     : https://prove2.me/theorems/64ac23f5-8286-55e9-af2a-639e9c5ceb10
-- title:
--   Laplace-transform uniqueness of the q-scale function on the positive half-line
-- statement:
--   **Two `q`-scale functions of the same spectrally negative Levy process agree at every strictly positive reserve, once the Laplace-transform condition is non-vacuous.**
--
--   Let $X$ be a spectrally negative Levy process with Laplace exponent $\psi$, let $q\in\mathbb{R}$ be a discount rate and let $W,W':\mathbb{R}\to\mathbb{R}$ be two $q$-scale functions of $X$, in the sense of Avram--Palmowski--Pistorius p. 5 (3.4): $W(y)=0$ for $y<0$, $W(y)\geq 0$ for $y\geq 0$, $W$ is continuous and nondecreasing on $[0,\infty)$, and for every $\theta\geq 0$ with $q<\psi(\theta)$,
--
--   $$\int_0^\infty e^{-\theta y}W(y)\,dy=\frac{1}{\psi(\theta)-q}.$$
--
--   Assume the transform condition is pinned on a **ray** of rates: there is $b$ with $q<\psi(\theta)$ for every $\theta>b$. Then
--
--   $$W(y)=W'(y)\qquad\text{for every }y>0.$$
--
--   The ray is the sharp non-vacuity hypothesis. A single rate does not determine a function: two nonnegative continuous nondecreasing functions can have the same $e^{-\theta_0y}$-weighted integral and differ. If instead $q\geq\psi(\theta)$ for all $\theta\geq 0$ the transform condition is vacuous, the predicate imposes no constraint at all, and uniqueness fails outright (see the companion node `p2m87ex_scale_uniqueness_vacuous_counterexample`).
--
--   The origin is not an exception: `ContinuousOn W (Ici 0)` forces $W(0)$ to be the right-hand limit of $W$, so two scale functions agreeing on $(0,\infty)$ agree at $0$ as well (`p2m87ex_scale_uniqueness_full`).
-- source:
--   Avram, Palmowski and Pistorius, 'On the optimal dividend problem for a spectrally negative Levy process', arXiv:math/0702893v1, p. 5, equation (3.4) (the q-scale function); Kyprianou (2006), Chapter 8 (the q-scale function W^{(q)} and its uniqueness).

import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.p2m87ex_scale_uniqueness
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : AvramDividend.Classical.SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (b : ℝ)
    (hb : ∀ θ : ℝ, b < θ → 0 ≤ θ ∧ q < L.ψ θ)
    (W W' : ℝ → ℝ)
    (hW : AvramDividend.Classical.IsScaleFunction L q W)
    (hW' : AvramDividend.Classical.IsScaleFunction L q W') :
    ∀ y : ℝ, 0 < y → W y = W' y := by
  sorry
