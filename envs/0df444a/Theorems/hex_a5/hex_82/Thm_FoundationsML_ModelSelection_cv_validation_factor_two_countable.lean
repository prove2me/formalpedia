-- Prove2me | Theorems.hex_a5.hex_82.Thm_FoundationsML_ModelSelection_cv_validation_factor_two_countable
-- name    : FoundationsML.ModelSelection.cv_validation_factor_two_countable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:08:48.127134+00:00
-- url     : https://prove2.me/theorems/a582911d-d3c7-5ed2-9914-0ef2194bf5b4
-- title:
--   Fast-rate Proposition 4.3: $R(h_{S_1,k})\le2\widehat R_{S_2}(h_{S_1,k})+\frac2{m_2}\log\frac{\pi^2k^2}{6\delta}$ for all $k$
-- statement:
--   A fast-rate version of the uniform validation bound behind cross-validation (Proposition 4.3): up to a factor $2$, the validation error controls the true error of every candidate at the rate $\log k/m_2$ instead of $\sqrt{\log k/m_2}$.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$ and $c$ a target labeling. The sample is split into $S_1\sim D^{m_1}$, used for training, and an independent validation sample $S_2\sim D^{m_2}$ with $m_2\ge1$. For each $S_1$ and $k\ge1$, let $h_{S_1,k}$ be any hypothesis depending only on $S_1$, for instance the ERM solution over $H_k$, whose disagreement set with $c$ is measurable. Write $R(h)$ for the generalization error and $\widehat R_{S_2}(h)$ for the validation error. Then for every $\delta>0$, with probability at least $1-\delta$ over $(S_1,S_2)$, simultaneously for all $k\ge1$,
--   $$R(h_{S_1,k})\le2\,\widehat R_{S_2}(h_{S_1,k})+\frac{2}{m_2}\log\frac{\pi^2k^2}{6\delta}.$$
--
--   Proposition 4.3 bounds $|R(h_{S_1,k})-\widehat R_{S_2}(h_{S_1,k})|$ by $\varepsilon+\sqrt{\log k/m_2}$ via Hoeffding's inequality. Here the price of the countable family is $\frac{4\log k}{m_2}$, at the cost of the factor $2$ in front of the validation error. The proof follows the book's: condition on $S_1$, which fixes the hypotheses; bound each tail; and sum with weights $1/k^2$, using $\sum_k1/k^2=\pi^2/6$.
--
--   **Formalization Note.** The probability of the joint event is the outer measure under $D^{m_1}\otimes D^{m_2}$; no measurability in $S_1$ is assumed.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4, Proposition 4.3 and its proof (eq. 4.8, conditioning on S1 and summing over k with weights 1/k^2), pp. 68-69; exponential-moment (Chernoff) bound of Appendix D in place of Hoeffding's inequality

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Fast-rate ("factor-two") analogue of Proposition 4.3 for the cross-validation split
(Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.4,
Proposition 4.3 and its proof, pp. 68-69): with probability at least `1 − δ` over `(S₁, S₂)`, for all
`k ≥ 1`, `R(h_{S₁,k}) ≤ 2 R̂_{S₂}(h_{S₁,k}) + 2 log(π² k² / (6δ)) / m₂`. -/
theorem cv_validation_factor_two_countable {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (m1 m2 : ℕ) (hm2 : 0 < m2) (g : (Fin m1 → X) → ℕ → X → Y)
    (hA : ∀ S1 k, MeasurableSet {x | g S1 k x ≠ c x}) (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤
      (Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
        {p : (Fin m1 → X) × (Fin m2 → X) | ∀ k : ℕ, 1 ≤ k →
          GeneralizationError D c (g p.1 k) ≤ 2 * EmpiricalError p.2 c (g p.1 k) +
            2 * Real.log (Real.pi ^ 2 * k ^ 2 / (6 * δ)) / m2}).toReal := by sorry

end FoundationsML.ModelSelection
