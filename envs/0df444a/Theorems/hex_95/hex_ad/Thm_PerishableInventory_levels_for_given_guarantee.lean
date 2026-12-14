-- Prove2me | Theorems.hex_95.hex_ad.Thm_PerishableInventory_levels_for_given_guarantee
-- name    : PerishableInventory.levels_for_given_guarantee
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-11-25T02:23:12.946544+00:00
-- url     : https://prove2.me/theorems/95add6cd-a6c5-400c-91c0-aa082c6eecfe
-- title:
--   Section 5: levels sufficient for a given guarantee
-- statement:
--   For a desired factor $1+\epsilon$, the number of levels needed grows at most logarithmically with the shelf life. Let $\Gamma_K(m)$ be the factor of Theorem 4. For every shelf life $m\ge2$, every $\epsilon>0$ and every number of levels $K$:
--
--   1. if
--   $$K\ge\frac{\log m}{\log\{m(1+2\epsilon)/(m+2\epsilon)\}},$$
--   then $\Gamma_K(m)\le1+\epsilon$;
--   2. if $0<\epsilon\le1$ and $K\ge\lceil3\log(m)/\epsilon\rceil$, then $\Gamma_K(m)\le1+\epsilon$, and therefore, under the assumptions of Theorem 4 (i.i.d. nonnegative daily demand with finite mean, costs $h>0$, $p>0$, $w\ge0$),
--   $$C_K-B\le(1+\epsilon)(C^*-B).$$
--
--   Thus $\lceil3\log(m)/\epsilon\rceil$ levels suffice for every demand distribution and cost vector covered by Theorem 4. The paper obtains item 1 by bounding $f$ with its chord, so that $\Gamma_K(m)-1\le f(\omega_K)/2$, and item 2 from the bound $\log\{m(1+2\epsilon)/(m+2\epsilon)\}\ge\epsilon/3$ for $m\ge2$ and $0<\epsilon\le1$.
--
--   **Formalization Note** $\Gamma_K(m)$ is `menuFactor m K`, $C_K$ is `menuCost μ m h p w K`, $B$ is `nvCost μ h p` and $C^*$ is `optCost μ m h p w`. Differences in $[0,\infty]$ are truncated at $0$; since $B\le C^*\le C_K$ in the model, they are the ordinary ones. The condition in item 1 forces $K\ge2$, because its right side exceeds $1$ when $m\ge2$. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and the costs satisfy $h>0$, $p>0$, $w\ge0$; these are the standing assumptions of Section 3 of the paper. They are used only in the last claim.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 5, discussion after Theorem 4, p. 23.

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem levels_for_given_guarantee (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 2 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (ε : ℝ) (hε : 0 < ε) (K : ℕ) :
    (Real.log m / Real.log (m * (1 + 2 * ε) / (m + 2 * ε)) ≤ K → menuFactor m K ≤ 1 + ε) ∧
      (ε ≤ 1 → ⌈3 * Real.log m / ε⌉₊ ≤ K →
        menuFactor m K ≤ 1 + ε ∧
          menuCost μ m h p w K - ENNReal.ofReal (nvCost μ h p) ≤
            ENNReal.ofReal (1 + ε) * (optCost μ m h p w - ENNReal.ofReal (nvCost μ h p))) := by sorry

end PerishableInventory
