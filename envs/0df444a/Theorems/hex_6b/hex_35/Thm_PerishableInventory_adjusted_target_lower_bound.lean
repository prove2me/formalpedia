-- Prove2me | Theorems.hex_6b.hex_35.Thm_PerishableInventory_adjusted_target_lower_bound
-- name    : PerishableInventory.adjusted_target_lower_bound
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-13T18:51:49.56112+00:00
-- url     : https://prove2.me/theorems/6b356557-05cc-5c74-b8df-2e68470c09e6
-- title:
--   Theorem 2, Step 1: $C^*\ge g(s_{\rm adj})+\lambda_mw\,\mathbb E(s_{\rm adj}-Z)^+$
-- statement:
--   Under the assumptions of Theorem 1 (i.i.d. nonnegative daily demand with law $\mu$ and finite mean, shelf life $m\ge1$, costs $h>0$, $p>0$, $w\ge0$), let $\rho=p/(p+h)$, $\lambda_m=(1-\rho)/(1-\rho^m)$, $Z=D_0+\cdots+D_{m-1}$ and $s_{\rm adj}$ the adjusted target of eq. (10). Then the unrestricted optimum satisfies
--
--   $$C^*\ \ge\ g(s_{\rm adj})+\lambda_m\,w\,\mathbb E(s_{\rm adj}-Z)^+ ,$$
--
--   where $g(y)=h\,\mathbb E(y-D)^++p\,\mathbb E(D-y)^+$. This is Step 1 of the proof of Theorem 2 in the source paper. Represent $D_t=F^{-1}(U_t)$ with independent uniform $U_t$ and call a date low if $U_t\le\rho$, so each date is low with probability exactly $\rho$. In each run of low dates, select disjoint windows of length $m$ backward from the end; given $m$ low dates starting at $i$, their window is selected with probability $\lambda_m$, independently of the demands in the window and of the stock $Y_i$. Each selected window's positive surplus is at most the actual expiry in it, which gives $C^*\ge\min_{0\le y\le z^*}\{g(y)+\lambda_mw\,\mathbb E(y-Z)^+\}$, and the minimum is attained at $s_{\rm adj}$.
--
--   **Formalization Note** $s_{\rm adj}$ is passed with its defining equation, as in `adjusted_target_bound`, and $\mathbb E(s_{\rm adj}-Z)^+$ and $\mathbb P(Z\le s)$ are computed from the demands of a demand environment `S`; their values do not depend on the environment. $C^*$ is `optCost`. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and the costs satisfy $h>0$, $p>0$, $w\ge0$; these are the standing assumptions of Section 3 of the paper.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, arXiv:2612.23335 (https://arxiv.org/abs/2612.23335), Section 4.2, eq. (10) and Theorem 2, p. 13; proof in Online Appendix B.3, Step 1, pp. ec14-ec15.

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem adjusted_target_lower_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (S : DemandEnv μ) (sAdj : ℝ)
    (hsAdj : sAdj = sInf {s : ℝ | 0 ≤ s ∧ p ≤ (p + h) * (μ (Set.Iic s)).toReal +
      (1 - p / (p + h)) / (1 - (p / (p + h)) ^ m) * w *
        (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal}) :
    ENNReal.ofReal (mismatch μ h p sAdj + (1 - p / (p + h)) / (1 - (p / (p + h)) ^ m) * w *
        ∫ ω, max 0 (sAdj - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P)
      ≤ optCost μ m h p w := by sorry

end PerishableInventory
