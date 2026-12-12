-- Prove2me | Theorems.hex_c3.hex_28.Thm_SqueezeSense_lemma_8
-- name    : SqueezeSense.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:53.29458+00:00
-- url     : https://prove2.me/theorems/c3283c29-2409-53f4-883f-fbc0ec6095fc
-- title:
--   Lemma 8 — reduction via marginalisation
-- statement:
--   Let $m_1,\dots,m_M\in\mathbb R^n$ and $V\in\mathbb R^{n\times n}$ positive semidefinite. If $r_i\sim\mathcal N[m_i,V/M]$ are independent, then
--   $$\sum_{i=1}^M r_i\sim\mathcal N\Big[\sum_{i=1}^M m_i,\;V\Big]\qquad\text{(C10)}.$$
--
--   Differences from the source:
--   - encoding: M vectors (V/M is undefined for M = 0) → M ≥ 1; reason: excludes only the undefined case
--   - reading: N[m, V] as the density (C4) → Gaussian measure (Mathlib multivariateGaussian); reason: V is only positive semidefinite (as in Lemma 5)
-- source:
--   arXiv:2609.38678v1, Lemma 8, p. 27

import Mathlib

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 8 (reduction via marginalisation): for `M ≥ 1`, means `m₁, …, m_M ∈ ℝⁿ` and a positive
semidefinite `V`, independent `r_i ∼ N[m_i, V/M]` satisfy `Σ_i r_i ∼ N[Σ_i m_i, V]`. -/
theorem lemma_8 {n M : ℕ} (hM : 1 ≤ M) (m : Fin M → EuclideanSpace ℝ (Fin n))
    (V : Matrix (Fin n) (Fin n) ℝ) (hV : V.PosSemidef) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (r : Fin M → Ω → EuclideanSpace ℝ (Fin n))
    (hr : ∀ i, Measurable (r i)) (hind : iIndepFun r P)
    (hlaw : ∀ i, P.map (r i) = multivariateGaussian (m i) ((1 / (M : ℝ)) • V)) :
    P.map (fun ω => ∑ i, r i ω) = multivariateGaussian (∑ i, m i) V := by sorry

end SqueezeSense
