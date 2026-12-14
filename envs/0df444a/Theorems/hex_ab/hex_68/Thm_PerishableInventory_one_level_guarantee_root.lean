-- Prove2me | Theorems.hex_ab.hex_68.Thm_PerishableInventory_one_level_guarantee_root
-- name    : PerishableInventory.one_level_guarantee_root
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-13T00:43:43.279536+00:00
-- url     : https://prove2.me/theorems/ab685881-bc16-5923-8795-f009327faeff
-- title:
--   Theorem 1 (one base-stock level: the centered guarantee with factor $\gamma_\star\approx1.5422$)
-- statement:
--   Consider a single perishable item reviewed periodically, with immediate replenishment, lost sales, oldest units sold first, and a shelf life of $m\ge1$ periods. Daily demands are i.i.d., nonnegative, with finite mean. Each period costs $h>0$ per unit left after demand, $p>0$ per unit of lost demand, and an extra $w\ge0$ per expiring unit. Let
--
--   - $C^*$ be the unrestricted optimum, the lowest expected long-run average cost of any policy, including policies that use the ages of all units on hand, all past demands and independent randomization;
--   - $C_1$ be the best base-stock cost, the lowest expected long-run average cost of ordering up to the same level every period;
--   - $B=g(z^*)$ be the one-period newsvendor cost, where $g(y)=h\,\mathbb E(y-D)^++p\,\mathbb E(D-y)^+$ and $z^*=\inf\{y\ge0:\mathbb P(D\le y)\ge p/(p+h)\}$ is the newsvendor target.
--
--   Let $x_\star=0.351580\ldots$ be the unique solution in $(0,1)$ of $\psi(x_\star)=1$, where $\psi(x)=e(1-x)\,x^{x/(1-x)}$, and let $\gamma_\star=1/(1-x_\star)=1.542211\ldots$. Then
--
--   $$C_1-C^*\le x_\star\,(C_1-B),\qquad C_1-B\le\gamma_\star\,(C^*-B).$$
--
--   Since $B\le C^*\le C_1$, tracking ages can save at most a fraction $x_\star\approx0.352$ of the best base stock's cost above the newsvendor benchmark, and, because $B\ge0$, $C_1\le\gamma_\star C^*<1.543\,C^*$. The bound holds for every shelf life, every such demand distribution and all such costs. This bound improves the one with $1/e$ in place of $x_\star$ from an earlier version of the paper, which is the item `one_level_guarantee`.
--
--   **Formalization Note** The root is passed as a real $x$ with $0<x<1$ and $e(1-x)x^{x/(1-x)}=1$, where the power is `Real.rpow`; the item `fixed_root_facts` shows that exactly one such $x$ exists and gives its digits. Costs take values in $[0,\infty]$, where subtraction is truncated at $0$; since $B\le C^*\le C_1$ holds in the model, the differences are the ordinary ones. $C^*$ is `optCost`, an infimum over all demand environments and all policies adapted to their information; $C_1$ is `menuCost … 1`, the same infimum restricted to policies whose targets take a single value; $B$ is `nvCost μ h p`. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and the costs satisfy $h>0$, $p>0$, $w\ge0$; these are the standing assumptions of Section 3 of the paper.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 4, Theorem 1 (One Base-Stock Level), eqs. (3) and (4), p. 9; proof in Online Appendix B.1, pp. ec9-ec13, which uses Lemma B.1, pp. ec6-ec9.

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem one_level_guarantee_root (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hψ : Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) = 1) :
    menuCost μ m h p w 1 - optCost μ m h p w
        ≤ ENNReal.ofReal x * (menuCost μ m h p w 1 - ENNReal.ofReal (nvCost μ h p)) ∧
      menuCost μ m h p w 1 - ENNReal.ofReal (nvCost μ h p)
        ≤ ENNReal.ofReal (1 / (1 - x)) *
            (optCost μ m h p w - ENNReal.ofReal (nvCost μ h p)) := by sorry

end PerishableInventory
