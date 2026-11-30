-- Prove2me | Theorems.hex_5c.hex_46.Thm_MetricTSPSublinear_claim_9_3_cost
-- name    : MetricTSPSublinear.claim_9_3_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:29:27.861149+00:00
-- url     : https://prove2.me/theorems/5c460bec-394a-5c6a-a3cc-37638bd3b47a
-- title:
--   Claims 9.2 and 9.3: query counts for MSF paths and children
-- statement:
--   The query counts of **Claims 9.2 and 9.3** of Azarmehr–Behnezhad.
--
--   Claim 9.2: "Given a vertex $v\notin S_{\mathrm{root}}$, let $x$ be the root of the subtree in $F_{\mathrm{root}}$ containing $v$. The path from $v$ to $x$ can be computed using $\widetilde O(n^{1+a_0})$ queries." Its proof says: "the query complexity is equal to $n$ times the number of iterations until a vertex of $S_{\mathrm{root}}$ is reached … Prim's algorithm reaches $S_{\mathrm{root}}$ within $\widetilde O(n^{a_0})$ iterations."
--
--   Claim 9.3: "Given a vertex $v\notin S_{\mathrm{root}}$, we can obtain the list of its children in $F_{\mathrm{root}}$ using $\widetilde O(n^{1+3a_0})$ queries." Its proof says: "We start by making a row query at $v$ … the number of candidate edges adjacent to $v$ is at most $n^{2a_0}$ … we go over all the $O(n^{2a_0})$ candidate edges $(v,u)$, and check if $u$ is the child of $v$ by recovering its path to the root (as in Claim 9.2)."
--
--   **Setting.**
--
--   1. $n\ge1$ and $a_0\ge0$.
--   2. Prim's algorithm runs $0\le I\le K n^{a_0}$ iterations, with the polylogarithmic factor collected into $K$. Each iteration makes one row query of $n$ distances, so the path computation of Claim 9.2 costs $Q_2=nI$ queries.
--   3. The vertex $v$ has $0\le D\le n^{2a_0}$ candidate edges. Claim 9.3 makes one row query at $v$ and then one Claim 9.2 path computation per candidate edge, so its cost satisfies $Q_3\le n+DQ_2$.
--
--   **Claim.**
--   $$Q_2\le K\,n^{1+a_0},\qquad Q_3\le(1+K)\,n^{1+3a_0}.$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.1, Claims 9.2 and 9.3 with their proofs (pp.35-36)

import Mathlib

namespace MetricTSPSublinear

theorem claim_9_3_cost (n a₀ K I Q₂ D Q₃ : ℝ) (hn : 1 ≤ n) (ha₀ : 0 ≤ a₀)
    (hI : 0 ≤ I ∧ I ≤ K * n ^ a₀) (hQ₂ : Q₂ = n * I)
    (hD : 0 ≤ D ∧ D ≤ n ^ (2 * a₀)) (hQ₃ : Q₃ ≤ n + D * Q₂) :
    Q₂ ≤ K * n ^ (1 + a₀) ∧ Q₃ ≤ (1 + K) * n ^ (1 + 3 * a₀) := by sorry

end MetricTSPSublinear
