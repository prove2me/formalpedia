-- Prove2me | Theorems.hex_83.hex_95.Thm_Kyprianou_Ch08_StageB_p2m87ex_scale_uniqueness_vacuous_counterexample
-- name    : Kyprianou.Ch08.StageB.p2m87ex_scale_uniqueness_vacuous_counterexample
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-01T10:46:42.660509+00:00
-- url     : https://prove2.me/theorems/8395f9d1-fb51-56b9-b910-1b75bf8f818c
-- title:
--   A vacuous Laplace-transform condition admits two distinct q-scale functions
-- statement:
--   **If the Laplace-transform condition of the scale-function predicate is vacuous, uniqueness fails.**
--
--   Let $X$ be a spectrally negative Levy process with Laplace exponent $\psi$ and let $q\in\mathbb{R}$. Suppose $q\geq\psi(\theta)$ for every $\theta\geq 0$. Then the transform clause of `IsScaleFunction` -- which requires $q<\psi(\theta)$ -- has an unsatisfiable hypothesis, so it is vacuously true. Consequently the two distinct functions
--
--   $$W_1(y)=\max\{y,0\},\qquad W_2(y)=2\max\{y,0\}$$
--
--   are **both** $q$-scale functions of $X$, and $W_1\neq W_2$.
--
--   This is the exact obstruction that any uniqueness statement for the scale function has to exclude: the transform condition must be satisfiable on a ray of discount rates.
-- source:
--   Avram, Palmowski and Pistorius, 'On the optimal dividend problem for a spectrally negative Levy process', arXiv:math/0702893v1, p. 5, equation (3.4) (the q-scale function); Kyprianou (2006), Chapter 8 (the q-scale function W^{(q)} and its uniqueness).

import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.p2m87ex_scale_uniqueness_vacuous_counterexample
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : AvramDividend.Classical.SpectrallyNegativeLevy P 𝓕)
    (q : ℝ)
    (hv : ∀ θ : ℝ, 0 ≤ θ → q ≥ L.ψ θ) :
    (AvramDividend.Classical.IsScaleFunction L q (fun y => max y 0)) ∧
    (AvramDividend.Classical.IsScaleFunction L q (fun y => 2 * max y 0)) ∧
    ((fun y => max y 0) ≠ (fun y => 2 * max y 0)) := by
  sorry
