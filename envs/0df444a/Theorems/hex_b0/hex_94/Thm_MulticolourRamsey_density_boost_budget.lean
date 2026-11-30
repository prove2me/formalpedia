-- Prove2me | Theorems.hex_b0.hex_94.Thm_MulticolourRamsey_density_boost_budget
-- name    : MulticolourRamsey.density_boost_budget
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T14:28:00.402173+00:00
-- url     : https://prove2.me/theorems/b094cda9-094d-5baf-b9d1-7e6f4c953e2b
-- title:
--   Lemmas 4.3 and 4.6 — count and square-root budgets for density boosts
-- statement:
--   Let $B$ be the finite set of density-boost steps for one colour, and let $\lambda_j$ be the boost at step $j$. Suppose $t,\lambda_0>0$, $0<\delta\le 1/4$, and $\lambda_j\ge\lambda_0$ for every $j\in B$. Assume the multiplicative estimate from equation (13), $\frac{\delta}{4}\prod_{j\in B}(1+\lambda_j/t)\le 1+\delta$.
--
--   If $\lambda_0\le t$, then $|B|\le 4t\log(1/\delta)/\lambda_0$. If $\lambda_0\le\delta t$, then $\sum_{j\in B}\sqrt{\lambda_j}\le 7t\log(1/\delta)/\sqrt{\lambda_0}$. Summing the second estimate over colours gives the bound in Lemma 4.6.
-- source:
--   Balister, Bollobás, Campos, Griffiths, Hurley, Morris, Sahasrabudhe and Tiba, Upper bounds for multicolour Ramsey numbers, arXiv:2410.17197v2, §4 pp. 10–12, Lemmas 4.3 and 4.6 and equation (13). https://arxiv.org/html/2410.17197v2#S4

import Mathlib
open scoped BigOperators

namespace MulticolourRamsey

theorem density_boost_budget (ι : Type*) (B : Finset ι) (lam : ι → ℝ)
    (δ t lam₀ : ℝ) (hδ : 0 < δ) (hδmax : δ ≤ 1 / 4) (ht : 0 < t)
    (h₀ : 0 < lam₀) (hlam : ∀ j ∈ B, lam₀ ≤ lam j)
    (hprod : δ / 4 * (∏ j ∈ B, (1 + lam j / t)) ≤ 1 + δ) :
    (lam₀ ≤ t → (B.card : ℝ) ≤ 4 * Real.log (1 / δ) * t / lam₀) ∧
      (lam₀ ≤ δ * t →
        (∑ j ∈ B, Real.sqrt (lam j)) ≤ 7 * Real.log (1 / δ) * t / Real.sqrt lam₀) := by sorry

end MulticolourRamsey
