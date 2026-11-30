-- Prove2me | Theorems.hex_71.hex_c0.Thm_BatchMaxService_Metric_primTree_isTree
-- name    : BatchMaxService.Metric.primTree_isTree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:02:55.91685+00:00
-- url     : https://prove2.me/theorems/71c0e4ed-cf5e-50b5-a9ac-87eea014e117
-- title:
--   Prim's algorithm returns a spanning tree of the terminals
-- statement:
--   For every nonempty terminal set $A\subseteq X$, the concrete deterministic Prim implementation `primTree` on the complete metric graph over $A$ returns a tree whose vertex set is exactly $A$.
--
--   Together with the weight bound for Prim this shows that Algorithm 4's tree is a terminal spanning tree, the object whose weight $\mathrm{MST}(A)$ drives the waiting threshold.
-- source:
--   Lu, Ren, Liu, Tang, Online Service with Per-Batch Maximum Delays, STOC 2027 submission #218, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/218.pdf, Section 5.3, Terminal MSTs (printed p. 18) and Algorithm 4 line 7 (printed p. 19)

import Mathlib
import Definitions.hex_e4.hex_40.Def_BatchMaxService_Metric_PrimTraversal

namespace BatchMaxService.Metric

/-- Prim returns a tree whose vertex set is exactly the terminal set. -/
theorem primTree_isTree {n : ℕ} [MetricSpace (Fin n)] (A : Finset (Fin n)) (hA : A.Nonempty) :
    IsTree (primTree A).1 ∧ (primTree A).1.vertices = A := by sorry

end BatchMaxService.Metric
