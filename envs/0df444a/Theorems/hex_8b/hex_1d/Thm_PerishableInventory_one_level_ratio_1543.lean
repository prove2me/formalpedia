-- Prove2me | Theorems.hex_8b.hex_1d.Thm_PerishableInventory_one_level_ratio_1543
-- name    : PerishableInventory.one_level_ratio_1543
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-13T00:43:44.79879+00:00
-- url     : https://prove2.me/theorems/8b1d0acb-34b0-52f3-86c3-50ce6045a57b
-- title:
--   Corollary of Theorem 1 (the $1.543$ ratio guarantee)
-- statement:
--   Under the assumptions of Theorem 1 (i.i.d. nonnegative daily demand with law $\mu$ and finite mean, shelf life $m\ge1$, costs $h>0$, $p>0$, $w\ge0$), the best base-stock cost $C_1$ and the unrestricted optimum $C^*$ satisfy
--
--   $$C_1\le1.543\,C^*.$$
--
--   The paper obtains $C_1\le\gamma_\star C^*$ from Theorem 1 because $B\ge0$, and $\gamma_\star=1.542211\ldots<1.543$. This is the guarantee in the title of the paper.
--
--   **Formalization Note** Both sides are elements of $[0,\infty]$; $C_1$ is `menuCost μ m h p w 1`, $C^*$ is `optCost μ m h p w`, and $1.543$ is the rational number $1543/1000$. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and the costs satisfy $h>0$, $p>0$, $w\ge0$; these are the standing assumptions of Section 3 of the paper.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 4, discussion after Theorem 1, p. 10 ("In particular, C_1 <= gamma_star C*"); abstract and title.

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem one_level_ratio_1543 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) :
    menuCost μ m h p w 1 ≤ ENNReal.ofReal (1543 / 1000) * optCost μ m h p w := by sorry

end PerishableInventory
