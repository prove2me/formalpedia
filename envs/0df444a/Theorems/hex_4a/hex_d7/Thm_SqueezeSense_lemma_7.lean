-- Prove2me | Theorems.hex_4a.hex_d7.Thm_SqueezeSense_lemma_7
-- name    : SqueezeSense.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:51.851192+00:00
-- url     : https://prove2.me/theorems/4ad73556-adbc-59d5-be22-66b3dc8363a6
-- title:
--   Lemma 7 — reduction via change of variable
-- statement:
--   Let $m\in\mathbb R^n$, $V\in\mathbb R^{n\times n}$ positive semidefinite, $A\in\mathbb R^{n\times n}$ invertible and $r_0\in\mathbb R^n$. If $r\sim\mathcal N[m,V]$ then
--   $$Ar+r_0\sim\mathcal N[Am+r_0,\;AVA^{\mathsf T}].$$
--
--   Differences from the source:
--   - reading: N[m, V] as the density (C4) → N[m, V] as the Gaussian measure (Mathlib multivariateGaussian); the law of A r + r₀ is the push-forward; reason: the density needs V ≻ 0 while V is only positive semidefinite (as in Lemma 5)
-- source:
--   arXiv:2609.38678v1, Lemma 7, p. 27

import Mathlib

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 7 (reduction via change of variable): if `r ∼ N[m, V]` (`V` positive semidefinite), `A`
is invertible and `r₀ ∈ ℝⁿ`, then `A r + r₀ ∼ N[A m + r₀, A V Aᵀ]`. -/
theorem lemma_7 {n : ℕ} (m r₀ : EuclideanSpace ℝ (Fin n)) (V A : Matrix (Fin n) (Fin n) ℝ)
    (hV : V.PosSemidef) (hA : IsUnit A) :
    (multivariateGaussian m V).map (fun r => WithLp.toLp 2 (A.mulVec (WithLp.ofLp r)) + r₀) =
      multivariateGaussian (WithLp.toLp 2 (A.mulVec (WithLp.ofLp m)) + r₀) (A * V * A.transpose) := by sorry

end SqueezeSense
