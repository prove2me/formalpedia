-- Prove2me | Theorems.hex_a6.hex_40.Thm_PerishableInventory_expiry_cost_shelf_life_bound
-- name    : PerishableInventory.expiry_cost_shelf_life_bound
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-13T00:43:47.098772+00:00
-- url     : https://prove2.me/theorems/a640268b-f3dc-5e78-9df1-7c9a3edad5da
-- title:
--   Proposition 3 (expiry cost and shelf life)
-- statement:
--   Under the assumptions of Theorem 1 (i.i.d. nonnegative daily demand with law $\mu$ and finite mean, shelf life $m\ge1$, costs $h>0$, $p>0$, $w\ge0$), let $x_\star$ and $\gamma_\star=1/(1-x_\star)$ be the constants of Theorem 1, $\rho=p/(p+h)$, and
--
--   $$\tau_m=\frac{w}{mh}\min\left\{x_\star,\ \rho^m\,\frac{1-\rho^{m-1}}{1-\rho^m}\right\}.$$
--
--   Then the best base-stock cost $C_1$ and the unrestricted optimum $C^*$ satisfy
--
--   $$C_1\ \le\ \left(1+\frac{(\gamma_\star-1)\tau_m}{\gamma_\star-1+\tau_m}\right)C^*\qquad\text{and}\qquad C_1\ \le\ \frac{mh+w}{mh+(1-x_\star)w}\,C^*.$$
--
--   This is Proposition 3 (Expiry Cost and Shelf Life), eq. (13). The paper combines $C_1-C^*\le\tau_mB$, which follows from eq. (11), from Theorem 1 and from $mhW(z^*)\le B$, with $C_1-C^*\le(\gamma_\star-1)(C^*-B)$, and equates the two bounds. The second bound requires only $w/(mh)$, the cost of writing off a unit relative to holding it throughout its life; its factor equals $2/(2-x_\star)<1.214$ when these costs are equal and increases to $\gamma_\star$ as $w/(mh)$ grows. The bound of an earlier version of the paper, with $e^{-1}$ in place of $x_\star$, is the item `expiry_price_bound`.
--
--   **Formalization Note** The root is passed as a real $x$ with $0<x<1$ and $e(1-x)x^{x/(1-x)}=1$, where the power is `Real.rpow`; the item `fixed_root_facts` shows that exactly one such $x$ exists and gives its digits. Thus $\gamma_\star-1=x/(1-x)$, and $\tau_m$ is passed with its defining equation. Both sides are elements of $[0,\infty]$. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and the costs satisfy $h>0$, $p>0$, $w\ge0$; these are the standing assumptions of Section 3 of the paper.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 4.3, Proposition 3 (Expiry Cost and Shelf Life), eq. (13), and the discussion after it, p. 14; proof in Online Appendix B.4, pp. ec19-ec20.

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem expiry_cost_shelf_life_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hψ : Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) = 1) (τ : ℝ)
    (hτ : τ = w / (m * h) *
      min x ((p / (p + h)) ^ m * ((1 - (p / (p + h)) ^ (m - 1)) / (1 - (p / (p + h)) ^ m)))) :
    menuCost μ m h p w 1
        ≤ ENNReal.ofReal (1 + x / (1 - x) * τ / (x / (1 - x) + τ)) * optCost μ m h p w ∧
      menuCost μ m h p w 1
        ≤ ENNReal.ofReal ((m * h + w) / (m * h + (1 - x) * w)) * optCost μ m h p w := by sorry

end PerishableInventory
