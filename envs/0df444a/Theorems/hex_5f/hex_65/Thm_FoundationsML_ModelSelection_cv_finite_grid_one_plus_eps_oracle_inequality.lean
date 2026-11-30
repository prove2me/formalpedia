-- Prove2me | Theorems.hex_5f.hex_65.Thm_FoundationsML_ModelSelection_cv_finite_grid_one_plus_eps_oracle_inequality
-- name    : FoundationsML.ModelSelection.cv_finite_grid_one_plus_eps_oracle_inequality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:27:38.284841+00:00
-- url     : https://prove2.me/theorems/5f65762d-f9b7-5fa8-adb8-f2d3de9c3227
-- title:
--   Cross-validation over a finite grid: $R(h_{\mathrm{CV}})\le(1+\varepsilon)^2R(h_{S_1,k})+O(\log(K/\delta)/(\varepsilon m_2))$ w.p. $1-\delta$
-- statement:
--   A fast-rate, high-probability guarantee for cross-validation over a finite parameter grid.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$ and $c$ a target labeling. The sample is split into a training sample $S_1\sim D^{m_1}$ and an independent validation sample $S_2\sim D^{m_2}$, $m_2\ge1$. For each $S_1$ and grid point $k\in\{0,\dots,K-1\}$, let $h_{S_1,k}$ be a hypothesis trained on $S_1$ with measurable disagreement set, and let $k_{\mathrm{cv}}(S_1,S_2)$ be any minimizer over the grid of the validation error $\widehat R_{S_2}(h_{S_1,k})$, as in (4.7). Let $0<\varepsilon\le1$ and $\delta>0$. Then, with probability at least $1-\delta$ over $(S_1,S_2)\sim D^{m_1}\otimes D^{m_2}$, simultaneously for every grid point $k$,
--   $$R\big(h_{S_1,k_{\mathrm{cv}}}\big)\le(1+\varepsilon)^2\,R\big(h_{S_1,k}\big)+\frac{(1+\varepsilon)(3+\varepsilon)\log(2K/\delta)}{2\varepsilon\,m_2}.$$
--
--   Compared with the additive bound $R(h_{S_1,k})+\sqrt{2\log(K/\delta)/m_2}$, the excess term is of order $\log(K/\delta)/m_2$ rather than $\sqrt{\log(K/\delta)/m_2}$, at the price of a multiplicative factor $(1+\varepsilon)^2$. When the best grid point has small error, cross-validation therefore converges at the fast rate $1/m_2$.
--
--   **Formalization Note.** The probability is the measure of the event under $D^{m_1}\otimes D^{m_2}$, converted to a real number. No measurability of $k_{\mathrm{cv}}$ or of the event is assumed; the lower bound holds for the product measure (an outer measure on non-measurable sets).
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4 (cross-validation, selection rule eq. (4.7) and the conditioning-on-S1 argument of Theorem 4.4), pp. 68-71; multiplicative Chernoff-type bounds of Appendix D

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Multiplicative `(1+ε)` oracle inequality for cross-validation over a finite grid of `K` parameter
values (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018,
Section 4.4, eq. (4.7) and Theorem 4.4, pp. 68-71): with probability at least `1 - δ` over
`(S₁, S₂)`, simultaneously for every grid point `k`,
`R(h_{S₁,kcv}) ≤ (1+ε)² R(h_{S₁,k}) + (1+ε)(3+ε) log(2K/δ) / (2ε m₂)`. -/
theorem cv_finite_grid_one_plus_eps_oracle_inequality {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (m1 m2 : ℕ) (hm2 : 0 < m2) (K : ℕ) (g : (Fin m1 → X) → Fin K → X → Y)
    (hA : ∀ S1 j, MeasurableSet {x | g S1 j x ≠ c x})
    (kcv : (Fin m1 → X) → (Fin m2 → X) → Fin K)
    (hsel : ∀ S1 S2 j, EmpiricalError S2 c (g S1 (kcv S1 S2)) ≤ EmpiricalError S2 c (g S1 j))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤
      (Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
        {p : (Fin m1 → X) × (Fin m2 → X) | ∀ k : Fin K,
          GeneralizationError D c (g p.1 (kcv p.1 p.2)) ≤
            (1 + ε) ^ 2 * GeneralizationError D c (g p.1 k) +
              (1 + ε) * (3 + ε) * Real.log (2 * K / δ) / (2 * ε * m2)}).toReal := by sorry

end FoundationsML.ModelSelection
