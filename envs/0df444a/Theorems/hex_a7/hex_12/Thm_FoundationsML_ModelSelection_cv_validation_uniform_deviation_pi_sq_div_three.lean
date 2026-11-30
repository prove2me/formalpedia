-- Prove2me | Theorems.hex_a7.hex_12.Thm_FoundationsML_ModelSelection_cv_validation_uniform_deviation_pi_sq_div_three
-- name    : FoundationsML.ModelSelection.cv_validation_uniform_deviation_pi_sq_div_three
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:50:07.870729+00:00
-- url     : https://prove2.me/theorems/a7129408-f663-52fd-b005-7dace428b795
-- title:
--   Proposition 4.3 with the constant $\pi^2/3$: uniform validation deviation of cross-validation candidates
-- statement:
--   Uniform deviation of the validation errors of the candidates in cross-validation (Proposition 4.3), with the exact constant $\pi^2/3$ obtained in the book's proof.
--
--   Let $D$ be a probability distribution on a measurable space $X$ and $c:X\to\{-1,+1\}$ a measurable target. Fix $\alpha\in(0,1)$ and $m$ with $m_1=(1-\alpha)m$ and $m_2=\alpha m\ge1$ integers. A sample $S=(S_1,S_2)$ is drawn from $D^{m_1}\otimes D^{m_2}$. For each $k\ge1$, let $h_{S_1,k}$ be a measurable $\{-1,+1\}$-valued hypothesis that depends only on $S_1$. Then for every $\varepsilon>0$, with probability at least $1-\frac{\pi^2}{3}e^{-2\alpha m\varepsilon^2}$, simultaneously for all $k\ge1$,
--   $$\big|R(h_{S_1,k})-\widehat R_{S_2}(h_{S_1,k})\big|\le\varepsilon+\sqrt{\frac{\log k}{\alpha m}}.$$
--
--   The proof on p. 69 bounds the failure probability by $\sum_{k\ge1}\frac{2}{k^2}e^{-2\alpha m\varepsilon^2}=\frac{\pi^2}{3}e^{-2\alpha m\varepsilon^2}$ and only then relaxes it to $4e^{-2\alpha m\varepsilon^2}$, the form stated in Proposition 4.3 (`cv_validation_uniform_deviation`). This theorem keeps the sharper constant $\pi^2/3\approx3.29$.
--
--   **Formalization Note.** No measurability of $S_1\mapsto h_{S_1,k}$ is assumed, so the good event need not be measurable, and the product measure is then evaluated as an outer measure. The lower bound holds in that sense: every $S_1$-section has validation probability at least $1-\frac{\pi^2}{3}e^{-2\alpha m\varepsilon^2}$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4, Proposition 4.3 and its proof (Eq. 4.8 and the union-bound display), pp. 68-69

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Proposition 4.3 with the sharp union-bound constant of its proof (Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, pp. 68–69): the failure probability is
at most `Σ_{k≥1} (2/k²) e^{−2αmε²} = (π²/3) e^{−2αmε²}` (`< 4 e^{−2αmε²}`), so with probability at
least `1 − (π²/3) e^{−2αmε²}`, `|R(h_{S1,k}) − R̂_{S2}(h_{S1,k})| ≤ ε + sqrt(log k / (αm))` for all
`k ≥ 1`. -/
theorem cv_validation_uniform_deviation_pi_sq_div_three {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (m m1 m2 : ℕ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hm1 : (m1 : ℝ) = (1 - α) * m) (hm2 : (m2 : ℝ) = α * m) (hm2pos : 0 < m2)
    (g : (Fin m1 → X) → ℕ → (X → ℝ))
    (hg : ∀ S1 k x, g S1 k x = 1 ∨ g S1 k x = -1) (hg_meas : ∀ S1 k, Measurable (g S1 k))
    (ε : ℝ) (hε : 0 < ε) :
    1 - Real.pi ^ 2 / 3 * Real.exp (-2 * (α * m) * ε ^ 2) ≤
      (Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
        {p : (Fin m1 → X) × (Fin m2 → X) | ∀ k : ℕ, 1 ≤ k →
          |GeneralizationError D c (g p.1 k) - EmpiricalError p.2 c (g p.1 k)| ≤
            ε + Real.sqrt (Real.log k / (α * m))}).toReal := by sorry

end FoundationsML.ModelSelection
