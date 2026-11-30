-- Prove2me | Theorems.hex_d7.hex_d0.Thm_FoundationsML_ModelSelection_cv_validation_one_plus_eps_two_sided_countable
-- name    : FoundationsML.ModelSelection.cv_validation_one_plus_eps_two_sided_countable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:52:21.259425+00:00
-- url     : https://prove2.me/theorems/d7d03742-ce6d-5301-add8-9c8e4a9d2d9f
-- title:
--   Two-sided Proposition 4.3 with constant $1+\varepsilon$, uniformly over $k$
-- statement:
--   A two-sided, fast-rate version of the uniform validation bound behind cross-validation (Proposition 4.3), with multiplicative constants arbitrarily close to $1$.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$ and $c$ a target labeling. The sample is split into $S_1\sim D^{m_1}$, used for training, and an independent validation sample $S_2\sim D^{m_2}$ with $m_2\ge1$. For each $S_1$ and $k\ge1$, let $h_{S_1,k}$ be any hypothesis depending only on $S_1$, whose disagreement set with $c$ is measurable. Write $R(h)$ for the generalization error and $\widehat R_{S_2}(h)$ for the validation error, and set $L_k=\log\frac{\pi^2k^2}{3\delta}$. Then for every $0<\varepsilon\le1$ and $\delta>0$, with probability at least $1-\delta$ over $(S_1,S_2)$, simultaneously for all $k\ge1$,
--   $$R(h_{S_1,k})\le(1+\varepsilon)\,\widehat R_{S_2}(h_{S_1,k})+\frac{(1+\varepsilon)^2L_k}{2\varepsilon m_2}
--   \quad\text{and}\quad
--   \widehat R_{S_2}(h_{S_1,k})\le(1+\varepsilon)\,R(h_{S_1,k})+\frac{L_k}{\varepsilon m_2}.$$
--
--   Proposition 4.3 controls $|R-\widehat R_{S_2}|$ additively at the rate $\sqrt{\log k/m_2}$. Here both directions hold up to the factor $1+\varepsilon$, with additive terms of order $\log(k/\delta)/(\varepsilon m_2)$. Optimizing $\varepsilon$ gives deviations of order $\sqrt{R\log(k/\delta)/m_2}+\log(k/\delta)/m_2$. For $\varepsilon=1$ compare `cv_validation_multiplicative_two_sided_countable`. The proof follows the book's: condition on $S_1$, bound each tail, and sum with weights $1/k^2$.
--
--   **Formalization Note.** The probability of the joint event is the outer measure under $D^{m_1}\otimes D^{m_2}$; no measurability in $S_1$ is assumed.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4, Proposition 4.3 and its proof (conditioning on S1 and summing over k with weights 1/k^2), pp. 68-69; exponential-moment (Chernoff) bounds of Appendix D in place of Hoeffding's inequality

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Two-sided multiplicative analogue of Proposition 4.3 with constant `1 + ε` for the cross-validation
split (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.4,
Proposition 4.3 and its proof, pp. 68-69): for `0 < ε ≤ 1`, with probability at least `1 − δ`, for all
`k ≥ 1`, `R(h_k) ≤ (1+ε) R̂_{S₂}(h_k) + (1+ε)² L_k/(2ε m₂)` and `R̂_{S₂}(h_k) ≤ (1+ε) R(h_k) + L_k/(ε m₂)`,
where `L_k = log(π² k² / (3δ))`. -/
theorem cv_validation_one_plus_eps_two_sided_countable {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (m1 m2 : ℕ) (hm2 : 0 < m2) (g : (Fin m1 → X) → ℕ → X → Y)
    (hA : ∀ S1 k, MeasurableSet {x | g S1 k x ≠ c x})
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤
      (Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
        {p : (Fin m1 → X) × (Fin m2 → X) | ∀ k : ℕ, 1 ≤ k →
          GeneralizationError D c (g p.1 k) ≤ (1 + ε) * EmpiricalError p.2 c (g p.1 k) +
            (1 + ε) ^ 2 * Real.log (Real.pi ^ 2 * k ^ 2 / (3 * δ)) / (2 * ε * m2) ∧
          EmpiricalError p.2 c (g p.1 k) ≤ (1 + ε) * GeneralizationError D c (g p.1 k) +
            Real.log (Real.pi ^ 2 * k ^ 2 / (3 * δ)) / (ε * m2)}).toReal := by sorry

end FoundationsML.ModelSelection
