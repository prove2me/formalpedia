-- Prove2me | Theorems.hex_9f.hex_1f.Thm_FoundationsML_ModelSelection_prob_sum_gt_le_split
-- name    : FoundationsML.ModelSelection.prob_sum_gt_le_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:00:00.398128+00:00
-- url     : https://prove2.me/theorems/9f1ff61d-1228-5b27-9a6c-a520109ec63d
-- title:
--   $\mathbb P[X_1+X_2>\varepsilon]\le\mathbb P[X_1>\varepsilon/2]+\mathbb P[X_2>\varepsilon/2]$
-- statement:
--   The union-bound splitting of a sum event, used in the proof of the SRM guarantee (Theorem 4.2).
--
--   Let $\mu$ be a measure on a measurable space $\Omega$, let $X_1,X_2:\Omega\to\mathbb R$ be arbitrary functions, and let $\varepsilon\in\mathbb R$. Then
--   $$\mu\big[X_1+X_2>\varepsilon\big]\le\mu\Big[X_1>\frac\varepsilon2\Big]+\mu\Big[X_2>\frac\varepsilon2\Big].$$
--
--   In the proof of Theorem 4.2 it combines the uniform-deviation failure over all $H_k$ (Eq. 4.5) with the Hoeffding failure for the fixed comparator $h$, splitting the confidence term into two halves.
--
--   **Formalization Note.** No measurability of $X_1,X_2$ is assumed. For non-measurable events, $\mu$ is evaluated as an outer measure, and the inequality still holds. Probabilities are in $[0,\infty]$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, proof of Theorem 4.2, p. 66 ('for any two random variables X1 and X2, if X1 + X2 > eps, then either X1 or X2 must be larger than eps/2')

import Mathlib

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- The event-splitting step in the proof of Theorem 4.2 (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, p. 66): if `X₁ + X₂ > ε` then `X₁ > ε/2` or
`X₂ > ε/2`, so `P[X₁ + X₂ > ε] ≤ P[X₁ > ε/2] + P[X₂ > ε/2]`. Holds for any measure, as an
outer-measure inequality (no measurability of `X₁`, `X₂` needed). -/
theorem prob_sum_gt_le_split {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X₁ X₂ : Ω → ℝ) (ε : ℝ) :
    μ {ω | ε < X₁ ω + X₂ ω} ≤ μ {ω | ε / 2 < X₁ ω} + μ {ω | ε / 2 < X₂ ω} := by sorry

end FoundationsML.ModelSelection
