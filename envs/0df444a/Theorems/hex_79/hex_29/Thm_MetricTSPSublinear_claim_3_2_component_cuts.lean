-- Prove2me | Theorems.hex_79.hex_29.Thm_MetricTSPSublinear_claim_3_2_component_cuts
-- name    : MetricTSPSublinear.claim_3_2_component_cuts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:24:10.180411+00:00
-- url     : https://prove2.me/theorems/79291371-f86d-4598-b413-651d8de7ba06
-- title:
--   Claim 3.2, step $(*)$: summing cut constraints over components
-- statement:
--   Step $(*)$ in the proof of **Claim 3.2** of Azarmehr–Behnezhad: "$K=\sum_ew_ex_e=\sum_i(w_i-w_{i-1})x(E_i)\overset{(*)}{\ge}\sum_i(w_i-w_{i-1})\frac{|C_i|-1}{2}\ge\frac M2$, where $(*)$ can be obtained by summing the LP condition $x(\delta(S))\ge1$ for $S\in C_i$." Here $C_i$ is the set of connected components with respect to edges of weight at most $w_{i-1}$. Every edge between two components has weight at least $w_i$, so it lies in $E_i$.
--
--   **Setting.**
--
--   1. $V$ is a finite vertex set, partitioned into blocks (the components $C_i$) by a labelling $b:V\to J$, where $J$ is a finite set of labels containing all $b(v)$.
--   2. $x(u,v)$ is a weight on ordered pairs (an LP solution written on both orientations).
--   3. Each block $S_j=\{v:b(v)=j\}$, $j\in J$, satisfies the cut constraint
--   $$x(\delta(S_j))=\sum_{u\in S_j}\sum_{v\notin S_j}x(u,v)\ge1 .$$
--
--   **Claim.** The total weight of the edges joining different blocks satisfies
--   $$\frac12\sum_{u,v:\ b(u)\ne b(v)}x(u,v)\ \ge\ \frac{|J|}{2}.$$
--
--   Since every crossing edge lies in $E_i$, this gives $x(E_i)\ge|C_i|/2\ge(|C_i|-1)/2$, which is step $(*)$.
--
--   **Formalization Note** Edges are counted on ordered pairs; the factor $\frac12$ turns this into the unordered edge weight when $x$ is symmetric. The identity behind the bound does not need symmetry.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 3, proof of Claim 3.2, step (*) (p.10)

import Mathlib

namespace MetricTSPSublinear

theorem claim_3_2_component_cuts {V ι : Type} [Fintype V] [DecidableEq ι] (b : V → ι) (J : Finset ι)
    (hJ : ∀ v, b v ∈ J) (x : V → V → ℝ)
    (hcut : ∀ j ∈ J, 1 ≤ ∑ u, ∑ v, (if b u = j ∧ b v ≠ j then x u v else 0)) :
    (J.card : ℝ) / 2 ≤ (1 / 2) * ∑ u, ∑ v, (if b u ≠ b v then x u v else 0) := by sorry

end MetricTSPSublinear
