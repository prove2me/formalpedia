-- Prove2me | Theorems.hex_49.hex_74.Thm_OnlineSteinitz_Reduction_gaussian_vector_tail
-- name    : OnlineSteinitz.Reduction.gaussian_vector_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:33:26.510132+00:00
-- url     : https://prove2.me/theorems/4974efb3-9d7d-4d6e-91ef-59b4771c8e75
-- title:
--   Norm tail of a random vector from directional subgaussian moments
-- statement:
--   Let $X$ be a measurable random vector in $\mathbb R^d$ on a probability space, and let $K>0$ be such that
--   $$\mathbb E\,e^{\langle\theta,X\rangle}\le e^{K^2\|\theta\|^2/2}\qquad\text{for every }\theta\in\mathbb R^d .$$
--   Then for every $s>0$,
--   $$\mathbb P\big(\|X\|_2>2K\sqrt{d+s}\big)\le e^{-s}.$$
--
--   This dimension-dependent tail is the vector step of Lemma 2.4 (bound (2.11)), where the source uses a $1/2$-net of the sphere; any argument giving the same bound may be used.
-- source:
--   Matteo Russo and Jiaye Wei, The Online Steinitz Problem, STOC 2027 submission #22, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/22.pdf, proof of Lemma 2.4, reduction of (2.11) to directional estimates (pp.10–11)

import Definitions.hex_91.hex_14.Def_OnlineSteinitz_Reduction_Randomness

open MeasureTheory
open scoped BigOperators
namespace OnlineSteinitz.Reduction

theorem gaussian_vector_tail {d : ℕ} {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (X : α → Vec d) (hX : Measurable X) (K : ℝ) (hK : 0 < K)
    (hmgf : ∀ θ : Vec d, ∫⁻ a, ENNReal.ofReal (Real.exp (inner ℝ θ (X a))) ∂P ≤
      ENNReal.ofReal (Real.exp (K ^ 2 * ‖θ‖ ^ 2 / 2)))
    (s : ℝ) (hs : 0 < s) :
    P {a | 2 * K * Real.sqrt (d + s) < ‖X a‖} ≤ ENNReal.ofReal (Real.exp (-s)) := by sorry

end OnlineSteinitz.Reduction
