-- Prove2me | Theorems.hex_65.hex_8e.Thm_FoundationsML_ModelSelection_cv_finite_grid_sqrt_oracle_inequality
-- name    : FoundationsML.ModelSelection.cv_finite_grid_sqrt_oracle_inequality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:36:27.152024+00:00
-- url     : https://prove2.me/theorems/658e9414-51c6-59c5-9779-f7ff4e171b5c
-- title:
--   Cross-validation over a finite grid: $R(h_{\mathrm{CV}})\le R(h_{S_1,k})+4\sqrt{3R(h_{S_1,k})L/m_2}+8L/m_2$ w.p. $1-\delta$
-- statement:
--   A variance-sensitive, high-probability guarantee for cross-validation over a finite parameter grid.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$ and $c$ a target labeling. The sample is split into a training sample $S_1\sim D^{m_1}$ and an independent validation sample $S_2\sim D^{m_2}$, $m_2\ge1$. For each $S_1$ and grid point $k\in\{0,\dots,K-1\}$, let $h_{S_1,k}$ be a hypothesis trained on $S_1$ with measurable disagreement set, and let $k_{\mathrm{cv}}(S_1,S_2)$ be any minimizer over the grid of the validation error $\widehat R_{S_2}(h_{S_1,k})$, as in (4.7). Fix a grid point $k$ and $\delta>0$, and write $L=\log(2K/\delta)$. Then, with probability at least $1-\delta$ over $(S_1,S_2)\sim D^{m_1}\otimes D^{m_2}$,
--   $$R\big(h_{S_1,k_{\mathrm{cv}}}\big)\le R\big(h_{S_1,k}\big)+4\sqrt{\frac{3\,R(h_{S_1,k})\,L}{m_2}}+\frac{8L}{m_2}.$$
--
--   The excess of cross-validation over the comparator $k$ thus interpolates between the slow rate $\sqrt{L/m_2}$ and the fast rate $L/m_2$, according to the error of the comparator trained on the same $S_1$. In particular, when some grid point fits the data well, cross-validation loses only $O(\log(K/\delta)/m_2)$.
--
--   **Formalization Note.** The probability is the measure of the event under $D^{m_1}\otimes D^{m_2}$, converted to a real number. No measurability of $k_{\mathrm{cv}}$ or of the event is assumed; the lower bound holds for the product measure (an outer measure on non-measurable sets).
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4 (cross-validation, selection rule eq. (4.7) and the conditioning-on-S1 argument of Theorem 4.4), pp. 68-71; multiplicative Chernoff-type bounds of Appendix D

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Variance-sensitive high-probability oracle inequality for cross-validation over a finite grid of
`K` parameter values (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
2018, Section 4.4, eq. (4.7) and Theorem 4.4, pp. 68-71): for a fixed grid point `k`, with probability
at least `1 - δ` over `(S₁, S₂)`, with `L = log(2K/δ)`,
`R(h_{S₁,kcv}) ≤ R(h_{S₁,k}) + 4 √(3 R(h_{S₁,k}) L / m₂) + 8 L / m₂`. -/
theorem cv_finite_grid_sqrt_oracle_inequality {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (m1 m2 : ℕ) (hm2 : 0 < m2) (K : ℕ) (g : (Fin m1 → X) → Fin K → X → Y)
    (hA : ∀ S1 j, MeasurableSet {x | g S1 j x ≠ c x})
    (kcv : (Fin m1 → X) → (Fin m2 → X) → Fin K)
    (hsel : ∀ S1 S2 j, EmpiricalError S2 c (g S1 (kcv S1 S2)) ≤ EmpiricalError S2 c (g S1 j))
    (k : Fin K) (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤
      (Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
        {p : (Fin m1 → X) × (Fin m2 → X) |
          GeneralizationError D c (g p.1 (kcv p.1 p.2)) ≤ GeneralizationError D c (g p.1 k) +
            4 * Real.sqrt (3 * GeneralizationError D c (g p.1 k) * Real.log (2 * K / δ) / m2) +
            8 * Real.log (2 * K / δ) / m2}).toReal := by sorry

end FoundationsML.ModelSelection
