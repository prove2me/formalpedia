-- Prove2me | Theorems.hex_b8.hex_9b.Thm_PerishableInventory_one_level_guarantee
-- name    : PerishableInventory.one_level_guarantee
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-11-25T01:38:20.906648+00:00
-- url     : https://prove2.me/theorems/b89bd628-258f-4fca-9928-fd839babc342
-- title:
--   Theorem 1 (one base-stock level: centered $e/(e-1)$ guarantee)
-- statement:
--   Consider a single perishable item reviewed periodically, with immediate replenishment, lost sales, oldest units sold first, and a shelf life of $m\ge1$ periods. Daily demands are i.i.d., nonnegative, with finite mean. Each period costs $h>0$ per unit left after demand, $p>0$ per unit of lost demand, and an extra $w\ge0$ per expiring unit. Let
--
--   1. $C^*$ be the unrestricted optimum, the lowest expected long-run average cost of any policy, including policies that use the ages of all units on hand, all past demands and independent randomization;
--   2. $C_1$ be the best base-stock cost, the lowest expected long-run average cost of ordering up to the same level every period;
--   3. $B=g(z^*)$ be the one-period newsvendor cost, where $g(y)=h\,\mathbb E(y-D)^++p\,\mathbb E(D-y)^+$ and $z^*=\inf\{y\ge0:\mathbb P(D\le y)\ge p/(p+h)\}$ is the newsvendor target.
--
--   Then
--
--   $$\left(1-e^{-1}\right)\left(C_1-B\right)\le C^*-B.$$
--
--   Since $B\le C^*\le C_1$, this says that tracking ages can save at most a fraction $1/e\approx0.368$ of the best base stock's cost above the newsvendor benchmark, and, because $B\ge0$, that $C_1\le\frac{e}{e-1}\,C^*\approx1.582\,C^*$. The bound holds for every shelf life, every such demand distribution and all such costs.
--
--   **Formalization Note** Costs take values in $[0,\infty]$ (`ℝ≥0∞`), where subtraction is truncated at $0$; since $B\le C^*\le C_1$ holds in the model, both differences are the ordinary ones. $C^*$ is `optCost`, an infimum over all demand environments and all policies adapted to their information; $C_1$ is `menuCost … 1`, the same infimum restricted to policies whose targets take a single value. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and the costs satisfy $h>0$, $p>0$, $w\ge0$; these are the standing assumptions of Section 3 of the paper.
--
--   In the current version of the paper, Theorem 1 replaces $1/e$ by $x_\star=0.351580\ldots$, the root of $e(1-x)x^{x/(1-x)}=1$, and the factor $e/(e-1)$ by $\gamma_\star=1/(1-x_\star)=1.542211\ldots$; see the goal `one_level_guarantee_root`. This item keeps the earlier bound, which follows from the current one because $x_\star<1/e$, and which the paper derives from inequality (5), the case $r=s$ of Lemma B.1 (Section 4).
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 4, Theorem 1 (One Base-Stock Level), eq. (3), p. 9, of which this is the weaker form with 1/e in place of x_star; Section 4, eqs. (5) and (6) and the paragraph after them, pp. 10-11, which derive it from inequality (5), the case r = s of Lemma B.1.

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem one_level_guarantee (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) :
    ENNReal.ofReal (1 - Real.exp (-1)) *
        (menuCost μ m h p w 1 - ENNReal.ofReal (nvCost μ h p))
      ≤ optCost μ m h p w - ENNReal.ofReal (nvCost μ h p) := by sorry

end PerishableInventory
