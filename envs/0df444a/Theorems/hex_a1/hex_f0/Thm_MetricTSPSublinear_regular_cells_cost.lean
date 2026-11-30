-- Prove2me | Theorems.hex_a1.hex_f0.Thm_MetricTSPSublinear_regular_cells_cost
-- name    : MetricTSPSublinear.regular_cells_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:45:53.870463+00:00
-- url     : https://prove2.me/theorems/a1f078c9-ad78-4daa-97b1-1cec81282db6
-- title:
--   Lemma 9.1 proof: regular cells cost $O(n^{1+a})$ queries
-- statement:
--   The regular-cell cost bound in the **Proof of Lemma 9.1** (Section 9.3) of Azarmehr–Behnezhad: "Computing the regular-cell solutions requires only $O(n^{1+a})$ additional queries, since each regular cell can be processed using $O(|V_P|^2)$ queries, and $|V_P|\le n^a$."
--
--   **Setting.**
--
--   1. The vertex set is $\{0,\dots,n-1\}$.
--   2. The regular cells $P$ form a finite family. Their vertex sets $V_P$ are pairwise disjoint, and each has $|V_P|\le n^a$.
--   3. Processing cell $P$ costs at most $C\,|V_P|^2$ queries, where $C\ge0$.
--
--   **Claim.**
--   $$\sum_P\mathrm{cost}(P)\le C\,n^{1+a}.$$
--
--   This bound shows that the exact local solutions $K_P$ of all regular cells fit in the query budget of Lemma 9.1, which is dominated by the $\widetilde O(n^{2-a/10})$ queries of the other subroutines.
--
--   **Formalization Note** The case $n=0$ is included: all cells are then empty.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.3, Proof of Lemma 9.1, first paragraph (p.42)

import Mathlib

namespace MetricTSPSublinear

theorem regular_cells_cost {n : ℕ} {ι : Type} (cells : Finset ι) (V : ι → Finset (Fin n)) (a C : ℝ) (hC : 0 ≤ C)
    (hdisj : (cells : Set ι).PairwiseDisjoint V)
    (hsize : ∀ P ∈ cells, ((V P).card : ℝ) ≤ (n : ℝ) ^ a)
    (cost : ι → ℝ) (hcost : ∀ P ∈ cells, cost P ≤ C * ((V P).card : ℝ) ^ 2) :
    ∑ P ∈ cells, cost P ≤ C * (n : ℝ) ^ (1 + a) := by sorry

end MetricTSPSublinear
