-- Prove2me | Theorems.hex_80.hex_02.Thm_BatchMaxService_Metric_openTraversal_spec
-- name    : BatchMaxService.Metric.openTraversal_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:03:11.344143+00:00
-- url     : https://prove2.me/theorems/8002e920-6a79-58e9-b746-84e40f5e91e2
-- title:
--   Open depth-first traversal of a tree
-- statement:
--   Let $F$ be a tree on vertex set $V(F)\subseteq X$ (a connected forest whose edges have both ends in $V(F)$), with edge weights given by the metric $d$, and let $s,e\in V(F)$. The concrete open depth-first traversal `openTraversal F s e` (rooting scan followed by a depth-first tour in which the branch leading to $e$ is explored last) returns a walk $W$ such that
--
--   1. $W$ starts at $s$ and ends at $e$;
--   2. $W$ visits every vertex of $F$ and only vertices of $F$;
--   3. its length satisfies
--   $$\operatorname{len}(W)\le 2\,w(F),\qquad w(F)=\sum_{\{u,v\}\in E(F)}d(u,v).$$
--
--   This is the traversal used at the trigger of Algorithms 3 and 4: every edge off the $s$–$e$ path is used twice and every edge on it once.
-- source:
--   Lu, Ren, Liu, Tang, Online Service with Per-Batch Maximum Delays, STOC 2027 submission #218, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/218.pdf, Section 4.2 (printed p. 10, open depth first traversal), Algorithm 4 line 17 (printed p. 19), proof of Theorem 5.5 (printed p. 17)

import Mathlib
import Definitions.hex_cc.hex_41.Def_BatchMaxService_Metric_RequestInput
import Definitions.hex_e4.hex_40.Def_BatchMaxService_Metric_PrimTraversal

namespace BatchMaxService.Metric

/-- The open depth-first traversal of a tree starts at `s`, ends at `e`, visits exactly the
    vertices of the tree, and has length at most twice the tree weight. -/
theorem openTraversal_spec {n : ℕ} [MetricSpace (Fin n)] (F : MetricTree n) (hF : IsTree F)
    (s e : Fin n) (hs : s ∈ F.vertices) (he : e ∈ F.vertices) :
    (openTraversal F s e).1.head? = some s ∧ (openTraversal F s e).1.getLast? = some e ∧
    (∀ x ∈ F.vertices, x ∈ (openTraversal F s e).1) ∧
    (∀ x ∈ (openTraversal F s e).1, x ∈ F.vertices) ∧
    walkLength (openTraversal F s e).1 ≤ 2 * treeWeight F := by sorry

end BatchMaxService.Metric
