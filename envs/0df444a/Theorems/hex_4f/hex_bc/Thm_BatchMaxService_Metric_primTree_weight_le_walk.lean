-- Prove2me | Theorems.hex_4f.hex_bc.Thm_BatchMaxService_Metric_primTree_weight_le_walk
-- name    : BatchMaxService.Metric.primTree_weight_le_walk
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:03:10.293298+00:00
-- url     : https://prove2.me/theorems/4fbcf492-dcb2-5889-a95b-0e913ef0b15d
-- title:
--   Prim's tree is no heavier than any walk through the terminals
-- statement:
--   Let $A\subseteq X$ be nonempty and let $L=(v_0,\dots,v_\ell)$ be any finite walk in $X$ that visits every point of $A$ (it may also visit other sites). Then the tree $F$ returned by the concrete Prim implementation on $A$ satisfies
--   $$w(F)\le\operatorname{len}(L)=\sum_{i=1}^{\ell}d(v_{i-1},v_i).$$
--
--   Combined with the doubled Steiner-tree tour, this yields the inequality $\mathrm{MST}(A)\le 2\,\mathrm{ST}_X(A)$ of Lemma 5.7 for the tree actually computed by Algorithm 4.
-- source:
--   Lu, Ren, Liu, Tang, Online Service with Per-Batch Maximum Delays, STOC 2027 submission #218, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/218.pdf, Lemma 5.7 and its proof (printed p. 18); Algorithm 4 line 7 (printed p. 19)

import Mathlib
import Definitions.hex_cc.hex_41.Def_BatchMaxService_Metric_RequestInput
import Definitions.hex_e4.hex_40.Def_BatchMaxService_Metric_PrimTraversal

namespace BatchMaxService.Metric

/-- The Prim tree on `A` is no heavier than any walk visiting every point of `A`. -/
theorem primTree_weight_le_walk {n : ℕ} [MetricSpace (Fin n)] (A : Finset (Fin n))
    (hA : A.Nonempty) (L : List (Fin n)) (hL : ∀ x ∈ A, x ∈ L) :
    treeWeight (primTree A).1 ≤ walkLength L := by sorry

end BatchMaxService.Metric
