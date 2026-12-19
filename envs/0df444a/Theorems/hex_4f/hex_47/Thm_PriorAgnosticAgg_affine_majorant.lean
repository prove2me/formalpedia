-- Prove2me | Theorems.hex_4f.hex_47.Thm_PriorAgnosticAgg_affine_majorant
-- name    : PriorAgnosticAgg.affine_majorant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:39:24.482218+00:00
-- url     : https://prove2.me/theorems/4f479b09-7f39-5b5f-803b-51fa4fe572e9
-- title:
--   Two-point mixtures bounded by $c$ give an affine majorant through $(\lambda,c)$
-- statement:
--   Let $k:[0,1]\to\mathbb R$, let $0<\lambda<1$ and $c\in\mathbb R$. Suppose that every two-point mixture with mean $\lambda$ has $k$-average at most $c$:
--   $$\alpha\,k(a)+(1-\alpha)\,k(b)\le c\qquad\text{whenever }\alpha,a,b\in[0,1],\ \alpha a+(1-\alpha)b=\lambda .$$
--   Then $k$ has an affine majorant through the point $(\lambda,c)$: there is a slope $s\in\mathbb R$ with
--   $$k(p)\le c+s\,(p-\lambda)\qquad\text{for all }p\in[0,1].$$
--
--   This is the supporting-line form of the statement that the concave envelope of $k$ at $\lambda$ is attained by two-point mixtures. It is the analytic core of the reduction, in the proof of Lemma 3.3 (Eqn. (6)), from all mean-$\lambda$ forecast distributions to those supported on at most two points.
-- source:
--   arXiv:2604.24517v2, proof of Lemma 3.3 / Eqn. (6), pp. 10-11: 'every extreme point of the set K(lambda_2) must be supported on at most two points', hence sup over K(lambda_2) = sup over K_2(lambda_2)

import Mathlib

open MeasureTheory Set

namespace PriorAgnosticAgg
theorem affine_majorant (k : ℝ → ℝ) (lam c : ℝ) (h0 : 0 < lam) (h1 : lam < 1)
    (hc : ∀ α ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, α * a + (1 - α) * b = lam →
      α * k a + (1 - α) * k b ≤ c) :
    ∃ s : ℝ, ∀ p ∈ Icc (0:ℝ) 1, k p ≤ c + s * (p - lam) := by sorry
end PriorAgnosticAgg
