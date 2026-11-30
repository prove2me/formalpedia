-- Prove2me | Theorems.hex_aa.hex_63.Thm_BatchMaxService_Metric_primTree_approx
-- name    : BatchMaxService.Metric.primTree_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:03:11.302638+00:00
-- url     : https://prove2.me/theorems/aa63cfb2-e3a5-504f-99a6-df11193741eb
-- title:
--   Prim's tree is a 2-approximate connecting tree
-- statement:
--   For every nonempty terminal set $A\subseteq X$, the tree $F(A)$ returned by the concrete Prim implementation is a tree containing $A$ and satisfies
--   $$w(F(A))\le 2\,\mathrm{ST}_X(A).$$
--
--   Thus Algorithm 4 satisfies the hypothesis (5.13) of Proposition 5.6 with $\Gamma=\mathrm{MST}$ and $\rho=2$, exactly as in the proof of Theorem 5.8.
-- source:
--   Lu, Ren, Liu, Tang, Online Service with Per-Batch Maximum Delays, STOC 2027 submission #218, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/218.pdf, Lemma 5.7 and proof of Theorem 5.8 (printed p. 18)

import Mathlib
import Definitions.hex_e4.hex_40.Def_BatchMaxService_Metric_PrimTraversal

namespace BatchMaxService.Metric

/-- Lemma 5.7 in procedure form: the concrete Prim tree is a 2-approximate connecting tree. -/
theorem primTree_approx {n : ℕ} [MetricSpace (Fin n)] :
    TreeApproximation 2 (primTree (n := n)) := by sorry

end BatchMaxService.Metric
