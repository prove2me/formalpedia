-- Prove2me | Theorems.hex_cf.hex_4a.Thm_PerishableInventory_computing_a_base_stock_marks
-- name    : PerishableInventory.computing_a_base_stock_marks
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-13T00:43:57.882808+00:00
-- url     : https://prove2.me/theorems/cf4ac5f2-b59b-58d3-907d-a42e8abcdcf3
-- title:
--   Proposition 2 (computing a base stock from marks of a reversed store)
-- statement:
--   Under the assumptions of Theorem 1 (i.i.d. nonnegative daily demand with law $\mu$ and finite mean, shelf life $m\ge1$, costs $h>0$, $p>0$, $w\ge0$), let $F$ be the daily demand distribution function, $z_w^*=F^{-1}(p/(p+h+w))$ the lower quantile, $z^*$ the newsvendor target, $H_{\rm cal}=\max\{p,h+w\}$, $\gamma_\star$ the constant of Theorem 1, and
--
--   $$\widehat n=\left\lceil\left[\frac{H_{\rm cal}(p+h+w)}{hp(\gamma_\star-1)}\right]^2\right\rceil.$$
--
--   The procedure of Proposition 2 starts at $s_1=z_w^*$ and returns $z^*$ if $z_w^*=z^*$. Otherwise it sets $\eta=(z^*-z_w^*)/(H_{\rm cal}\sqrt{\widehat n})$. In iteration $j$ it draws independent demands $D_1,D_2,\dots$ through the first demand of at least $z^*$, runs a store that starts empty, orders up to $s_j$ every period and serves these demands in reverse order, lets $M_1$ indicate a mark on the first date (a small increase in $s_j$ raises that store's expiry on that date), and projects
--
--   $$s_j-\eta\big[(p+h)\mathbf 1_{\{D_1\le s_j\}}-p+wM_1\big]$$
--
--   onto $[z_w^*,z^*]$ to obtain $s_{j+1}$. At $s_j=z^*$ it uses left slopes, with $D_1<s_j$ in the indicator. It returns the average $\widehat s$ of $s_1,\dots,s_{\widehat n}$. Then
--
--   1. $\mathbb E_{\rm train}C(\widehat s)\le\gamma_\star C^*$, where the expectation is over the simulated demands and $C(s)$ is the long-run average cost of the base stock $s$;
--   2. the expected number of simulated demands is at most $\widehat n(p+h)/h$.
--
--   This is Proposition 2 (Computing a Base Stock). The procedure of an earlier version of the paper, with factor $e/(e-1)$, is the retired item `computing_a_base_stock_causal`.
--
--   **Formalization Note** The procedure is `markStock` in `perishable_inventory_marks`, applied to the demands of a demand environment `S` as the simulated draws, and `markDraws` counts the draws it uses. The expiry of the reversed store on the first date is `reversedFirstExpiry`, a difference of two window packings, and the mark `reversedFirstMark` is its right derivative below $z^*$ and its left derivative at $z^*$. The root is passed as a real $x$ with $0<x<1$ and $e(1-x)x^{x/(1-x)}=1$, where the power is `Real.rpow`; the item `fixed_root_facts` shows that exactly one such $x$ exists and gives its digits. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and the costs satisfy $h>0$, $p>0$, $w\ge0$; these are the standing assumptions of Section 3 of the paper.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 4.1, Proposition 2 (Computing a Base Stock) and the procedure after it, p. 12, with the marks introduced on p. 11; proof in Online Appendix B.2, pp. ec13-ec14.

import Mathlib
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem computing_a_base_stock_marks (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hψ : Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) = 1) (S : DemandEnv μ) :
    ∫⁻ ω, avgCost S m h p w (fun _ _ => markStock μ m h p w x (fun i => S.D i ω)) ∂S.P
        ≤ ENNReal.ofReal (1 / (1 - x)) * optCost μ m h p w ∧
      ∫⁻ ω, (markDraws μ m h p w x (fun i => S.D i ω) : ℝ≥0∞) ∂S.P
        ≤ ENNReal.ofReal ((markIterations h p w x : ℝ) * (p + h) / h) := by sorry

end PerishableInventory
