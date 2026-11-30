-- Prove2me | Theorems.hex_cd.hex_5f.Thm_MetricTSPSublinear_overview_cover_gap
-- name    : MetricTSPSublinear.overview_cover_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:41:39.054263+00:00
-- url     : https://prove2.me/theorems/cd5ff9ed-5ada-56b0-a6eb-29bbc4852ebb
-- title:
--   Sec 2.4: a conflict-graph vertex cover need not give a dominated union (depth constraint needed)
-- statement:
--   A concrete instance showing that the vertex-cover characterization stated in the **overview (Section 2.4, Dominated Subtrees)** of Azarmehr–Behnezhad needs the depth constraint of the main text.
--
--   The overview states: "It follows that a shortening yields a dominated tree if and only if the erased segments form a vertex cover in the conflict graph." Here two segments, the $i$-th on the path from $u\in T_1$ to the root $r$ and the $j$-th on the path from $v\in T_2$ to $r$, are in conflict if $i+j>d(u,v)$. Shortenings erase unit segments forming a rooted subtree.
--
--   **Instance.** Take three points $r=0$, $u=1$, $v=2$ with
--   $$d(u,r)=2,\qquad d(v,r)=1,\qquad d(u,v)=1 .$$
--   This is a metric. Let $T_1$ be the edge $ru$ of weight $2$ (two unit segments) and $T_2$ the edge $rv$ of weight $1$ (one unit segment). Each tree is dominated: $d_{T_1}(u,r)=2\le d(u,r)$ and $d_{T_2}(v,r)=1\le d(v,r)$.
--
--   **Claim.**
--
--   1. The conflicting index pairs are $\{(i,j)\in[1,2]\times[1,1]: i+j>1\}=\{(1,1),(2,1)\}$.
--   2. Erasing only the single segment of $v$ (a rooted subtree) covers every conflict.
--   3. Nevertheless the shortened union has $d_{T_\cup}(u,v)=2+0=2>1=d(u,v)$, so it is not dominated.
--
--   So covering the conflict graph is necessary but not sufficient. One also needs the depth condition that the kept length on $u$'s side is at most $d(u,v)$ whenever $v$'s side is fully erased. In the main text this is the constraint $d_t(v,o)\le d(v,x)$ for $x\notin F$ in (10), and the hypothesis $|P_u|\sigma\le d(u,v)$ in Claim 7.1 (`claim_7_1_domination`).
--
--   **Formalization Note** $d$ is given on $\mathrm{Fin}\,3$ by $d(x,y)=0$ if $x=y$, $2$ if $\{x,y\}=\{0,1\}$, and $1$ otherwise.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.4 overview (Dominated Subtrees, Figures 2.3-2.4), 'a shortening yields a dominated tree if and only if the erased segments form a vertex cover in the conflict graph' (p.9); compare constraint (10) and Claim 7.1

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric

namespace MetricTSPSublinear

theorem overview_cover_gap :
    let d : Fin 3 → Fin 3 → ℝ := fun x y => if x = y then 0 else if x.val + y.val = 1 then 2 else 1
    DoublingMST.IsMetric d ∧ d 1 0 = 2 ∧ d 2 0 = 1 ∧ d 1 2 = 1 ∧
    (Finset.Icc 1 2 ×ˢ Finset.Icc 1 1).filter (fun p : ℕ × ℕ => 1 < p.1 + p.2) = {(1, 1), (2, 1)} ∧
    (∀ p ∈ (Finset.Icc 1 2 ×ˢ Finset.Icc 1 1).filter (fun p : ℕ × ℕ => 1 < p.1 + p.2), p.2 = 1) ∧
    ((2 : ℝ) ≤ d 1 0 ∧ (1 : ℝ) ≤ d 2 0) ∧ d 1 2 < (2 : ℝ) + 0 ∧
    ¬ ((2 : ℝ) ≤ d 1 2) := by sorry

end MetricTSPSublinear
