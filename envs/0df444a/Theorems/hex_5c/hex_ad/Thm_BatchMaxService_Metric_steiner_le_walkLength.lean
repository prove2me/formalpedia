-- Prove2me | Theorems.hex_5c.hex_ad.Thm_BatchMaxService_Metric_steiner_le_walkLength
-- name    : BatchMaxService.Metric.steiner_le_walkLength
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:02:53.172177+00:00
-- url     : https://prove2.me/theorems/5cad9326-903d-5596-aed5-df9cc7f3b7ac
-- title:
--   A walk through the terminals is at least the Steiner cost
-- statement:
--   Let $A\subseteq X$ and let $W=(v_0,\dots,v_\ell)$ be a nonempty walk in $X$ visiting every point of $A$. Then
--   $$\mathrm{ST}_X(A)\le\operatorname{len}(W).$$
--
--   The source states this right after (3.3): a walk visiting all points of $A$ contains a connected graph spanning $A$, and removing repeated edges and cycles gives a tree of no greater weight. It is the movement lower bound (3.7) in the proof of Theorem 3.3.
-- source:
--   Lu, Ren, Liu, Tang, Online Service with Per-Batch Maximum Delays, STOC 2027 submission #218, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/218.pdf, Section 3.3, paragraph after (3.3) (printed p. 6) and inequality (3.7) (printed p. 7)

import Mathlib
import Definitions.hex_cc.hex_41.Def_BatchMaxService_Metric_RequestInput
import Definitions.hex_7f.hex_15.Def_BatchMaxService_Metric_Trees

namespace BatchMaxService.Metric

/-- A nonempty walk visiting every point of `A` is at least as long as the Steiner cost of `A`. -/
theorem steiner_le_walkLength {n : ℕ} [MetricSpace (Fin n)] (A : Finset (Fin n))
    (w : List (Fin n)) (hw : w ≠ []) (hA : ∀ x ∈ A, x ∈ w) :
    SteinerCost A ≤ ENNReal.ofReal (walkLength w) := by sorry

end BatchMaxService.Metric
