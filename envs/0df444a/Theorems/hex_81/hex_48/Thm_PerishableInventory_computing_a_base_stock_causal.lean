-- Prove2me | Theorems.hex_81.hex_48.Thm_PerishableInventory_computing_a_base_stock_causal
-- name    : PerishableInventory.computing_a_base_stock_causal
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-11-25T07:23:19.860411+00:00
-- url     : https://prove2.me/theorems/814879a6-7157-4dff-904f-391f95a3fd7b
-- title:
--   Proposition 2 (computing a base stock: guarantee and number of draws)
-- statement:
--   Under the assumptions of Theorem 1 (i.i.d. nonnegative daily demand with law $\mu$ and finite mean, shelf life $m\ge1$, costs $h>0$, $p>0$, $w\ge0$), let $F^{-1}(u)=\inf\{y:\mathbb P(D\le y)\ge u\}$ be the lower demand quantile and set
--
--   $$a=\frac{p}{p+h+w},\quad z_w^*=F^{-1}(a),\quad z^*=F^{-1}\!\left(\frac{p}{p+h}\right),\quad \alpha_{\min}=\frac{h}{p+h},\quad \sigma_{\rm grad}=\sqrt{2/\alpha_{\min}}\,\Bigl(\max\{h,p\}+\frac wm\Bigr),$$
--
--   $r=e/(e-1)$ and $n=\lceil[\sigma_{\rm grad}/(ha(r-1))]^2\rceil$. The procedure draws independent demands $\xi_0,\xi_1,\dots$ with law $\mu$. If $z^*\le{z_w^*}$ it returns $z^*$ and uses no draws. Otherwise it starts at $s_1=z_w^*$ and, for $j=1,\dots,n$, draws one pilot demand. If the pilot is below $z^*$, it sets $H_j=0$. Otherwise it draws a clearing cycle $D_1,\dots,D_N$, consisting of fresh draws up to and including the first draw at least $z^*$, and sets
--   $$H_j=\sum_{i=1}^{N}\bigl[(h+p)\mathbf 1_{\{D_i\le s_j\}}-p\bigr]+w\,|J^*|,$$
--   where $J^*$ is a maximizing collection for $P_{N-1}(s_j)$ on $D_1,\dots,D_{N-1}$. It then sets $s_{j+1}$ to the projection of $s_j-\eta H_j$ onto $[z_w^*,z^*]$, with $\eta=(z^*-z_w^*)/(\sigma_{\rm grad}\sqrt n)$, and finally returns $\widehat s=n^{-1}\sum_{j=1}^n s_j$.
--
--   Then, with $C(s)$ the long-run average cost of the base stock $s$ and $C^*$ the unrestricted optimum,
--
--   1. the expected cost of the returned base stock, averaged over the simulated draws, satisfies
--   $$\mathbb E_{\rm train}\,C(\widehat s)\le\frac{e}{e-1}\,C^*;$$
--   2. the expected number of draws used is at most $2n$.
--
--   The iteration count depends only on the costs and the shelf life. The statement does not cover the paper's claim about the number of arithmetic operations per draw.
--
--   **Formalization Note** The procedure is `calibratedStock` (returned level) and `calibDraws` (number of draws) in `perishable_inventory_calibration`, run on the demand sequence of a demand environment `S`, which is i.i.d. with law $\mu$; $\mathbb E_{\rm train}$ is the integral over that environment, and $C(\widehat s)$ is the average cost of the constant target $\widehat s$. The size $|J^*|$ is supplied by an arbitrary function `count` that returns the number of windows of some maximizing collection, depends only on the demands it is given before position $n$ (so $J^*$ is computed from $D_1,\dots,D_{N-1}$ alone, as in the procedure), and is jointly measurable in the cycle demands and the level, so the statement covers every such choice of $J^*$. Expectations are taken in $[0,\infty]$. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and the costs satisfy $h>0$, $p>0$, $w\ge0$; these are the standing assumptions of Section 3 of the paper.
--
--   The iteration count $n$ equals the paper's $\widehat n=\lceil[(e-1)(p+h+w)\sigma_{\rm grad}/(hp)]^2\rceil$, since $a=p/(p+h+w)$ and $r-1=1/(e-1)$.
-- source:
--   M. Hu (2026), A 1.582 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper (manuscript of Dec 2026, not yet posted), Section 4.1, Proposition 2 (Computing a Base Stock), p. 10, with the procedure stated after it, pp. 10-11.

import Mathlib
import Definitions.hex_72.hex_da.Def_perishable_inventory_calibration

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem computing_a_base_stock_causal (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (count : (ℕ → ℝ) → ℕ → ℝ → ℕ)
    (hcount : ∀ c n s, ∃ J ∈ windowCollections m n,
      ∑ i ∈ J, windowSurplus m c (fun _ => s) i = packing m n c (fun _ => s) ∧
        J.card = count c n s)
    (hmeas : ∀ n, Measurable (fun cs : (ℕ → ℝ) × ℝ => (count cs.1 n cs.2 : ℝ)))
    (hcausal : ∀ (c c' : ℕ → ℝ) (n : ℕ) (s : ℝ), (∀ k < n, c k = c' k) →
      count c n s = count c' n s)
    (S : DemandEnv μ) :
    ∫⁻ ω, avgCost S m h p w (fun _ _ => calibratedStock μ m h p w count (fun i => S.D i ω)) ∂S.P
        ≤ ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) * optCost μ m h p w ∧
      ∫⁻ ω, (calibDraws μ m h p w count (fun i => S.D i ω) : ℝ≥0∞) ∂S.P
        ≤ 2 * (calibIterations m h p w : ℝ≥0∞) := by sorry

end PerishableInventory
