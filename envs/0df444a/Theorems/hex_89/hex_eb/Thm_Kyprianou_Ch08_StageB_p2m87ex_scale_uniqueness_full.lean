-- Prove2me | Theorems.hex_89.hex_eb.Thm_Kyprianou_Ch08_StageB_p2m87ex_scale_uniqueness_full
-- name    : Kyprianou.Ch08.StageB.p2m87ex_scale_uniqueness_full
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-01T10:46:29.070445+00:00
-- url     : https://prove2.me/theorems/89eb3ccf-1a84-5639-9d6b-4b4dc7702fee
-- title:
--   Laplace-transform uniqueness of the q-scale function on the whole line
-- statement:
--   **Two `q`-scale functions of the same spectrally negative Levy process agree everywhere, once the Laplace-transform condition is non-vacuous on a ray.**
--
--   With the hypotheses of `p2m87ex_scale_uniqueness` (a spectrally negative Levy process with Laplace exponent $\psi$, a discount $q$, two $q$-scale functions $W,W'$, and a ray of rates $\theta>b$ on which $q<\psi(\theta)$ holds), the two scale functions agree at **every** reserve:
--
--   $$W(y)=W'(y)\qquad\text{for every }y\in\mathbb{R}.$$
--
--   On $(-\infty,0)$ both vanish by definition; on $(0,\infty)$ they agree by `p2m87ex_scale_uniqueness`; at the origin the value is pinned by continuity from the right, so no separate normalisation $W(0)=0$ is needed and none is assumed.
-- source:
--   Avram, Palmowski and Pistorius, 'On the optimal dividend problem for a spectrally negative Levy process', arXiv:math/0702893v1, p. 5, equation (3.4) (the q-scale function); Kyprianou (2006), Chapter 8 (the q-scale function W^{(q)} and its uniqueness).

import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.p2m87ex_scale_uniqueness_full
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : AvramDividend.Classical.SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (b : ℝ)
    (hb : ∀ θ : ℝ, b < θ → 0 ≤ θ ∧ q < L.ψ θ)
    (W W' : ℝ → ℝ)
    (hW : AvramDividend.Classical.IsScaleFunction L q W)
    (hW' : AvramDividend.Classical.IsScaleFunction L q W') :
    ∀ y : ℝ, W y = W' y := by
  sorry
