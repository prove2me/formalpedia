-- Prove2me | Theorems.hex_a9.hex_df.Thm_MetricTSPSublinear_subquadratic_time_budget
-- name    : MetricTSPSublinear.subquadratic_time_budget
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:14:44.481058+00:00
-- url     : https://prove2.me/theorems/a9df7d20-1f88-5729-8979-c059083942ba
-- title:
--   Section 9.4: the total running time is $O(n^{2-a/10})$
-- statement:
--   The time accounting of **Section 9.4 (Subquadratic Time)** of Azarmehr–Behnezhad. The section's cost statements are:
--
--   - "The terminal sets $S_{\mathrm{base}}$ and the $r$-nets $N$ can be obtained in time $\widetilde O(n^{2-a_0})$ and $\widetilde O(n^{2-a/10})$, same as their query complexities."
--   - "For computing local solutions, since the subproblems involve $\widetilde O(n^{a_0})$ vertices, we can use standard polynomial-time LP solvers."
--   - "The multiplicative weights algorithm of Chekuri and Quanrud … in $\widetilde O(|S|^2)$ time. Since $|S|=\widetilde O(n^{1-a})$, this is $\widetilde O(n^{2-2a})$ time. During terminal refinement we also apply it to $S\cup N$, whose size is $\widetilde O(n^{1-a/10})$, giving $\widetilde O(n^{2-a/5})$ time for these calls."
--
--   The section also assumes that "$a_0\ge a>0$ are sufficiently small constants."
--
--   **Setting.**
--
--   1. $n\ge1$ and $0<a\le a_0\le1$.
--   2. The local LP solver runs in time polynomial of degree $c$ in the subproblem size $n^{a_0}$, on at most $n$ subproblems. The smallness assumption on $a_0$ is made explicit as $c\,a_0\le1/2$.
--   3. The five running times satisfy:
--      1. $T_1\le n^{2-a_0}$ for the base terminals;
--      2. $T_2\le n^{2-a/10}$ for the $r$-nets;
--      3. $T_3\le n\,(n^{a_0})^c$ for the local LPs;
--      4. $T_4\le(n^{1-a})^2$ for Chekuri–Quanrud on $S$ (and the Claim 9.12 conversion);
--      5. $T_5\le(n^{1-a/10})^2$ for Chekuri–Quanrud on $S\cup N$.
--
--   **Claim.**
--   $$T_1+T_2+T_3+T_4+T_5\le5\,n^{2-a/10}.$$
--
--   So the whole algorithm runs in time $\widetilde O(n^{2-a/10})$, which is subquadratic. Polylogarithmic factors are omitted. The bound $T_4$ is exactly where the Chekuri–Quanrud $\widetilde O(|S|^2)$ solver is needed: a solver for the Cut LP running in time $|S|^{2+\delta}$ would put $(1-a)(2+\delta)$ in place of $2-2a$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.4, pp.42-43

import Mathlib

namespace MetricTSPSublinear

theorem subquadratic_time_budget (n a a₀ c T₁ T₂ T₃ T₄ T₅ : ℝ) (hn : 1 ≤ n) (ha : 0 < a) (haa : a ≤ a₀) (ha₀ : a₀ ≤ 1)
    (hca : c * a₀ ≤ 1 / 2)
    (h₁ : T₁ ≤ n ^ (2 - a₀)) (h₂ : T₂ ≤ n ^ (2 - a / 10)) (h₃ : T₃ ≤ n * (n ^ a₀) ^ c)
    (h₄ : T₄ ≤ (n ^ (1 - a)) ^ 2) (h₅ : T₅ ≤ (n ^ (1 - a / 10)) ^ 2) :
    T₁ + T₂ + T₃ + T₄ + T₅ ≤ 5 * n ^ (2 - a / 10) := by sorry

end MetricTSPSublinear
