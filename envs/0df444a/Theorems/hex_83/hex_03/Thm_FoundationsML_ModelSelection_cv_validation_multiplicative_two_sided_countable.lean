-- Prove2me | Theorems.hex_83.hex_03.Thm_FoundationsML_ModelSelection_cv_validation_multiplicative_two_sided_countable
-- name    : FoundationsML.ModelSelection.cv_validation_multiplicative_two_sided_countable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:29:53.277671+00:00
-- url     : https://prove2.me/theorems/83039062-9135-5b4f-a427-977c687c0b27
-- title:
--   Two-sided multiplicative Proposition 4.3: $R\le2\widehat R_{S_2}+s_k$, $\widehat R_{S_2}\le\frac32R+s_k$ for all $k$
-- statement:
--   A two-sided, fast-rate version of the uniform validation bound behind cross-validation (Proposition 4.3). Instead of an additive deviation $|R-\widehat R_{S_2}|\le\varepsilon+\sqrt{\log k/m_2}$, the true and validation errors are compared multiplicatively, with additive terms of order $\log k/m_2$.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$ and $c$ a target labeling. The sample is split into $S_1\sim D^{m_1}$, used for training, and an independent validation sample $S_2\sim D^{m_2}$ with $m_2\ge1$. For each $S_1$ and $k\ge1$, let $h_{S_1,k}$ be any hypothesis depending only on $S_1$, for instance the ERM solution over $H_k$, whose disagreement set with $c$ is measurable. Write $R(h)$ for the generalization error and $\widehat R_{S_2}(h)$ for the validation error, and set
--   $$s_k=\frac{2}{m_2}\log\frac{\pi^2k^2}{3\delta}.$$
--   Then for every $\delta>0$, with probability at least $1-\delta$ over $(S_1,S_2)$, simultaneously for all $k\ge1$,
--   $$R(h_{S_1,k})\le2\,\widehat R_{S_2}(h_{S_1,k})+s_k\qquad\text{and}\qquad\widehat R_{S_2}(h_{S_1,k})\le\frac32\,R(h_{S_1,k})+s_k .$$
--
--   The two inequalities together say that the validation error estimates the true error of every candidate up to constant factors and an additive $O(\log(k/\delta)/m_2)$. This is the sharper regime when the errors are small. The proof follows the book's: condition on $S_1$, which fixes the hypotheses; bound each tail; and sum with weights $1/k^2$.
--
--   **Formalization Note.** The probability of the joint event is the outer measure under $D^{m_1}\otimes D^{m_2}$; no measurability in $S_1$ is assumed.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4, Proposition 4.3 and its proof (conditioning on S1 and summing over k with weights 1/k^2), pp. 68-69; exponential-moment (Chernoff) bounds of Appendix D in place of Hoeffding's inequality

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Two-sided multiplicative analogue of Proposition 4.3 for the cross-validation split
(Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.4,
Proposition 4.3 and its proof, pp. 68-69): with probability at least `1 − δ`, for all `k ≥ 1`,
`R(h_k) ≤ 2 R̂_{S₂}(h_k) + s_k` and `R̂_{S₂}(h_k) ≤ (3/2) R(h_k) + s_k`,
where `s_k = 2 log(π² k² / (3δ)) / m₂`. -/
theorem cv_validation_multiplicative_two_sided_countable {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (m1 m2 : ℕ) (hm2 : 0 < m2) (g : (Fin m1 → X) → ℕ → X → Y)
    (hA : ∀ S1 k, MeasurableSet {x | g S1 k x ≠ c x}) (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤
      (Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
        {p : (Fin m1 → X) × (Fin m2 → X) | ∀ k : ℕ, 1 ≤ k →
          GeneralizationError D c (g p.1 k) ≤ 2 * EmpiricalError p.2 c (g p.1 k) +
            2 * Real.log (Real.pi ^ 2 * k ^ 2 / (3 * δ)) / m2 ∧
          EmpiricalError p.2 c (g p.1 k) ≤ 3 / 2 * GeneralizationError D c (g p.1 k) +
            2 * Real.log (Real.pi ^ 2 * k ^ 2 / (3 * δ)) / m2}).toReal := by sorry

end FoundationsML.ModelSelection
