-- Prove2me | Theorems.hex_db.hex_41.Thm_PerishableInventory_base_stock_average_cost
-- name    : PerishableInventory.base_stock_average_cost
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-11-25T01:25:33.528787+00:00
-- url     : https://prove2.me/theorems/db41a98a-d984-4528-afde-815bf44f654f
-- title:
--   Proposition 1 (average cost of a fixed target)
-- statement:
--   Let the daily demands $D_0,D_1,\dots$ be i.i.d. with law $\mu$, nonnegative and with finite mean, let the shelf life be $m\ge1$, and let the costs be $h>0$ (holding per unit left after demand), $p>0$ (per unit of lost demand) and $w\ge0$ (extra charge per expiring unit). Write
--
--   $$g(y)=h\,\mathbb E(y-D)^++p\,\mathbb E(D-y)^+$$
--
--   for the expected holding and lost-sales cost of one period at stock $y$, where $D\sim\mu$. For a fixed target $s\ge0$, write $P_n(s)$ for the largest total surplus of disjoint complete lifetime windows in periods $0,\dots,n-1$ when every target equals $s$ (see Proposition 1, first claim).
--
--   Then the limit
--
--   $$W(s)=\lim_{n\to\infty}\frac{\mathbb E\,P_n(s)}{n}$$
--
--   exists, and the expected long-run average cost of ordering up to $s$ every period, starting from an empty store, is
--
--   $$C(s)=g(s)+w\,W(s).$$
--
--   This is the second part of Proposition 1 of the paper: $W(s)$ is the mean expiry per period of the base stock $s$, and the average cost of a base stock splits into a one-period newsvendor term and an expiry term. The statement holds in every demand environment $S$.
--
--   **Formalization Note** The average cost is `avgCost S m h p w (fun _ _ => s)`, a $\limsup$ of averaged expected costs with values in $[0,\infty]$, and it is asserted to equal the real number $g(s)+wW(s)$. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and the costs satisfy $h>0$, $p>0$, $w\ge0$; these are the standing assumptions of Section 3 of the paper.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 3.1, Proposition 1 (FIFO Expiry), second and third sentences, p. 8; cost g and average cost C defined in Section 3, pp. 6-7; proof in Online Appendix A.2, pp. ec1-ec3.

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem base_stock_average_cost (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w)
    (S : DemandEnv μ) (s : ℝ) (hs : 0 ≤ s) :
    ∃ W : ℝ,
      Tendsto (fun n : ℕ => (∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P) / n)
        atTop (nhds W) ∧
      avgCost S m h p w (fun _ _ => s) = ENNReal.ofReal (mismatch μ h p s + w * W) := by sorry

end PerishableInventory
