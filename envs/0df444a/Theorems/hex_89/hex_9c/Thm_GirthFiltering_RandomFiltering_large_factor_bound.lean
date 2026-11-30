-- Prove2me | Theorems.hex_89.hex_9c.Thm_GirthFiltering_RandomFiltering_large_factor_bound
-- name    : GirthFiltering.RandomFiltering.large_factor_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:03:19.958578+00:00
-- url     : https://prove2.me/theorems/899c653b-04f7-4c81-8415-83de9e42302a
-- title:
--   Large-factor tuning: exponent $5/c$
-- statement:
--   Fix $c>5$. There are $D>0$ and $n_0$ such that for all integers $n\ge n_0$ and $1\le m\le n^2$, with $k(n)=c\ln n/\ln\ln n$,
--   $$\ln\ln n>0,\qquad k(n)>1,\qquad \bigl(8mn(2m+1)\bigr)^{1/(k(n)-1)}\le D\,(\ln n)^{5/c}.$$
--
--   This is the asymptotic computation of Section 3.3 showing that the tuned estimator runs in time $O(m(\log n)^{5/c})$.
-- source:
--   Yablon, Approximating the Girth of an Undirected, Weighted Graph for Larger Approximation Factors (STOC 2027 submission #59), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/59.pdf, Section 3.3, p. 8 (choice $k=c\log n/\log\log n$, $c>5$)

import Definitions.hex_22.hex_c6.Def_GirthFiltering_RandomFiltering_ListGraph
open scoped ENNReal

namespace GirthFiltering.RandomFiltering

theorem large_factor_bound (c : ℝ) (hc : 5 < c) :
    ∃ D : ℝ, 0 < D ∧ ∃ n₀ : ℕ, ∀ n q : ℕ, n₀ ≤ n → 1 ≤ q → q ≤ n ^ 2 →
      0 < Real.log (Real.log (n : ℝ)) ∧ 1 < highFactor n c ∧
      Real.rpow (sizeFactor n q) (1 / (highFactor n c - 1)) ≤
        D * Real.rpow (Real.log (n : ℝ)) (5 / c) := by sorry

end GirthFiltering.RandomFiltering
