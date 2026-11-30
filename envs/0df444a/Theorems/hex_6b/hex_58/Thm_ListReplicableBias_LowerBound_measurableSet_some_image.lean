-- Prove2me | Theorems.hex_6b.hex_58.Thm_ListReplicableBias_LowerBound_measurableSet_some_image
-- name    : ListReplicableBias.LowerBound.measurableSet_some_image
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:00:23.001284+00:00
-- url     : https://prove2.me/theorems/6b587a9a-0d75-5961-87a5-bca69ea74493
-- title:
--   Sets of vector outputs are measurable in the output space
-- statement:
--   The output space of a coin-bias estimator is $\mathbb R^d\cup\{\bot\}$, the disjoint union of the Borel space $\mathbb R^d$ (with the sup norm) and an isolated failure point $\bot$. If $s\subseteq\mathbb R^d$ is a Borel set, then $s$, viewed as a set of (non-failure) outputs, is measurable in this output space.
--
--   In particular every finite list $L\subseteq\mathbb R^d$ and every single output $\{y\}$ is a measurable output event, as required to speak of $\Pr(Y\in L_p)$ in Definition 3.3 of the source.
-- source:
--   Chen–Bastan–Pavan–Vinodchandran, The Price of List Replicability: Tight Bounds for Bias Estimation, STOC 2027 submission #681, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/681.pdf, Definition 3.3, PDF p. 3

import Mathlib
import Definitions.hex_a7.hex_69.Def_ListReplicableBias_LowerBound_ListReplicability

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ListReplicableBias.LowerBound

/-- Vector outputs carry the Borel structure inside the output space. -/
theorem measurableSet_some_image {d : ℕ} (s : Set (Fin d → ℝ)) (hs : MeasurableSet s) :
    MeasurableSet (some '' s : Set (Option (Fin d → ℝ))) := by sorry

end ListReplicableBias.LowerBound
