-- Prove2me | Theorems.hex_6a.hex_9c.Thm_MindUpload_StratumShift_exactCompositionMargin
-- name    : MindUpload.StratumShift.exactCompositionMargin
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-07T00:49:46.641577+00:00
-- url     : https://prove2.me/theorems/6a9c7a8d-0008-5b3b-980f-ae48a08b1847
-- title:
--   Sharp margin and equality certificate under a validation-stratum composition shift
-- statement:
--   The mind-uploading validation guide calls for prespecified decision margins and held-out comparisons against controls. Consider a sensitivity check on a fixed set of evaluation strata such as task families. In each stratum $i$, two systems have a fixed score difference $d_i$ in $[\ell,u]$, where $\ell<u$. The baseline mixture of strata has weights $p_i$ and a replication has weights $q_i$. Both mixtures have the same total weight. The amount of weight redistributed, $\sum_i\max(q_i-p_i,0)$, is at most $r$. For probability weights this is the total variation distance.
--
--   Prove that the weighted margin after changing the composition satisfies
--   $$
--   \sum_i q_i d_i\ \ge\ \sum_i p_i d_i-r(u-\ell).
--   $$
--   Moreover, prove the exact equality criterion: the amount redistributed must equal $r$, every stratum receiving strictly more weight must have score difference $\ell$, and every stratum losing weight must have score difference $u$. The criterion covers zero budget, tied extrema and the case where the baseline cannot supply enough weight at the upper extreme.
--
--   This is a deterministic check on composition changes only: it does not cover fitting on test data, score changes within strata, or finite-sample confidence intervals. The formal statement only requires equal total weights and therefore holds even for signed weights.
-- source:
--   https://mind-upload.com/validation.html

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
open scoped BigOperators

namespace MindUpload.StratumShift

theorem exactCompositionMargin
    {I : Type*} [Fintype I] (p q d : I → ℝ) (l u r : ℝ)
    (hlu : l < u) (hb : ∀ i : I, l ≤ d i ∧ d i ≤ u)
    (hm : (∑ i, q i) = (∑ i, p i))
    (ht : (∑ i, max (q i - p i) 0) ≤ r) :
    let base := ∑ i, p i * d i
    let alt := ∑ i, q i * d i
    base - r * (u-l) ≤ alt ∧
      (alt = base - r * (u-l) ↔
        (∑ i, max (q i - p i) 0) = r ∧
        ∀ i : I, (p i < q i → d i = l) ∧ (q i < p i → d i = u)) := by sorry

end MindUpload.StratumShift
