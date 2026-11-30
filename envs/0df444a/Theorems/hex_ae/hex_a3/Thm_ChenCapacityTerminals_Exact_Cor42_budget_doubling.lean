-- Prove2me | Theorems.hex_ae.hex_a3.Thm_ChenCapacityTerminals_Exact_Cor42_budget_doubling
-- name    : ChenCapacityTerminals.Exact.Cor42.budget_doubling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:48:07.614128+00:00
-- url     : https://prove2.me/theorems/aea39b54-4dc0-42c4-b2fe-577f48a66442
-- title:
--   Corollary 4.2: budget doubling succeeds by $p\ge 2R$ at total cost $O(M\log R+nR)$
-- statement:
--   This is the budget-doubling step in the proof of Corollary 4.2 (the adaptive bound for an already conditioned rooted instance).
--
--   Let $f$ and $b$ be set functions on a family of candidate sets $X$, with $b(X)\ge 0$. Let $\lambda$ be the optimum value and let $R\ge 1$ satisfy
--   $$\lambda\, b(X)\le R\, f(X)\quad\text{for every }X,$$
--   that is, $R$ bounds the ratio $\lambda b(X)/f(X)$ from above. Fix a dyadic scale $L>0$ with $L\le\lambda$, and put $U=2L$. The statement has two parts.
--
--   1. **Success of the test.** For every budget $p\ge 2R$ the conditioning test at rate $U/p$ succeeds:
--   $$\frac{2L}{p}\, b(X)\le f(X)\quad\text{for every }X.$$
--   2. **Budget accounting.** Try the budgets $p=1,2,4,\dots$ in turn, and let $2^j$ be the first one with $2^j\ge 2R$. Then every earlier budget satisfies $2^i<2R$, and $2^j<4R$. If a budget $2^i$ costs $M+n\,2^i$, the total cost of all budgets tried is
--   $$\sum_{i=0}^{j}\bigl(M+n\,2^i\bigr)\le(\log_2 R+3)\,M+8nR .$$
--
--   Part 1 is the sentence "the test therefore succeeds as soon as $p\ge 2R$, since $f(X)\ge\lambda b(X)/R$", using $U\le 2\lambda$. Part 2 is the claim that the geometric budgets have total size $\tilde O(M+nR)$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.2, proof of Corollary 4.2 (paragraphs 'Try budgets p = 1, 2, 4, ...' and 'At a scale with L ≤ λ < U ...').

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Archimedean.Basic

namespace ChenCapacityTerminals.Exact.Cor42

theorem budget_doubling {X : Type} (f b : X → ℝ) (lam R L p : ℝ) (M n : ℕ)
    (hb : ∀ x, 0 ≤ b x) (hR : 1 ≤ R) (hratio : ∀ x, lam * b x ≤ R * f x)
    (hL : 0 < L) (hLl : L ≤ lam) (hp : 2 * R ≤ p) :
    (∀ x, (2 * L / p) * b x ≤ f x) ∧
    ∃ j : ℕ, 2 * R ≤ (2:ℝ) ^ j ∧ (∀ i < j, (2:ℝ) ^ i < 2 * R) ∧ (2:ℝ) ^ j < 4 * R ∧
      ((Finset.range (j + 1)).sum fun i => (M : ℝ) + n * (2:ℝ) ^ i) ≤
        (Real.logb 2 R + 3) * M + 8 * n * R := by sorry

end ChenCapacityTerminals.Exact.Cor42
