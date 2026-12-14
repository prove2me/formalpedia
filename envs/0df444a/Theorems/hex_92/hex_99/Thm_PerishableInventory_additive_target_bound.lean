-- Prove2me | Theorems.hex_92.hex_99.Thm_PerishableInventory_additive_target_bound
-- name    : PerishableInventory.additive_target_bound
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-11-25T02:19:03.722271+00:00
-- url     : https://prove2.me/theorems/9299bc80-4fb4-408b-943d-e658353b9f96
-- title:
--   Proposition 4 (a daily cost bound for a fixed target)
-- statement:
--   Under the assumptions of Theorem 1 (i.i.d. nonnegative daily demands $D_0,D_1,\dots$ with law $\mu$ and finite mean, shelf life $m\ge1$, costs $h>0$, $p>0$, $w\ge0$), let $Z=D_0+\cdots+D_{m-1}$ be the demand over one shelf life, $g(y)=h\,\mathbb E(y-D)^++p\,\mathbb E(D-y)^+$, and $z^*$ the newsvendor target. Define
--
--   $$s_0=\inf\{s\ge0:(p+h)\,\mathbb P(D\le s)+w\,\mathbb P(Z\le s)\ge p\}.$$
--
--   Then the expected long-run average cost $C(s_0)$ of ordering up to $s_0$ every period and the unrestricted optimum $C^*$ satisfy
--
--   $$C(s_0)-C^*\le g(s_0)-g(z^*).$$
--
--   The bound is the increase in the expected one-period holding and lost-sales cost from lowering the newsvendor target $z^*$ to $s_0$. Both $s_0$ and the bound use only the costs and the distributions of daily and lifetime demand.
--
--   **Formalization Note** The statement is made in an arbitrary demand environment `S`; $s_0$ is `additiveTarget S m h p w`, whose value depends only on $\mu$ and $m$. The left side is a truncated difference in $[0,\infty]$; since $C(s_0)\ge C^*$ in the model, it is the ordinary difference. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and the costs satisfy $h>0$, $p>0$, $w\ge0$; these are the standing assumptions of Section 3 of the paper.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 4.4, Proposition 4 (A Daily Cost Bound for a Fixed Target), p. 17; proof in Online Appendix B.5, p. ec22.

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem additive_target_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w)
    (S : DemandEnv μ) :
    avgCost S m h p w (fun _ _ => additiveTarget S m h p w) - optCost μ m h p w ≤
      ENNReal.ofReal (mismatch μ h p (additiveTarget S m h p w) - nvCost μ h p) := by sorry

end PerishableInventory
