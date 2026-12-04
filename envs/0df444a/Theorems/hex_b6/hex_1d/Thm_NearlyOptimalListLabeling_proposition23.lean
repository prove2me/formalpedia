-- Prove2me | Theorems.hex_b6.hex_1d.Thm_NearlyOptimalListLabeling_proposition23
-- name    : NearlyOptimalListLabeling.proposition23
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T21:57:36.39672+00:00
-- url     : https://prove2.me/theorems/b61d641d-a617-5707-a198-2dcbcdda3c2a
-- title:
--   Proposition 23 — tail with a restricted cumulative mean
-- statement:
--   Suppose the increments $Z_i$ satisfy the hypotheses of Lemma 21. Let $\mu=\sum_i\mathbb E[Z_i\mid Z_1,\ldots,Z_{i-1}]$. For $\rho_1<\rho_2$ and $-\rho_1<q\le 2\rho_2-\rho_1-2sC/B$,
--   $$
--   \Pr\!\left(\sum_i Z_i<-q,\ \rho_1\le\mu\le\rho_2\right)
--   \le \exp\!\left(-\frac{(\rho_1+q)^2}{4B\rho_2}\right).
--   $$
--
--   The interval endpoints and the threshold are deterministic reals.
--
--   **Formalization note.** The inequalities for $q$ imply $q+\rho_1>0$ and $q+\rho_1\le2(\rho_2-sC/B)$, so $\rho_2>sC/B\ge0$. Positivity of the denominator is a consequence of the existing hypotheses. The independent read-back records this implication.
-- source:
--   Bender et al., Nearly Optimal List Labeling, arXiv:2405.00807v1, §7, pp. 23–25. https://arxiv.org/pdf/2405.00807v1#page=24

import Definitions.hex_d1.hex_2c.Def_NearlyOptimalListLabeling_Concentration
open MeasureTheory

namespace NearlyOptimalListLabeling

theorem proposition23 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s : ℕ} (Z : Fin s → Ω → ℝ)
    {A B C r₁ r₂ q : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hAB : 4 * A ≤ B) (hB₁ : B ≤ 1)
    (hb : BoundedIncrements μ Z A) (hdrift : VarianceDrift μ Z B C) (hr : r₁ < r₂)
    (hq_lower : -r₁ < q) (hq_upper : q ≤ 2 * r₂ - r₁ - 2 * s * C / B) :
    μ.real {ω | processSum Z ω < -q ∧ r₁ ≤ sumOfMeans μ Z ω ∧ sumOfMeans μ Z ω ≤ r₂} ≤
      Real.exp (-((r₁ + q) ^ 2) / (4 * B * r₂)) := by sorry

end NearlyOptimalListLabeling
