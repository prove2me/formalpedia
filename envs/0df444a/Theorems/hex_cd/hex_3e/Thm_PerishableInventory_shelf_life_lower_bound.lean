-- Prove2me | Theorems.hex_cd.hex_3e.Thm_PerishableInventory_shelf_life_lower_bound
-- name    : PerishableInventory.shelf_life_lower_bound
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-13T18:52:13.210537+00:00
-- url     : https://prove2.me/theorems/cd3e3b6e-8608-592b-998a-f69ea856d687
-- title:
--   Theorem 2, eq. (11), lower bound: laws whose relative extra cost is at least $(1-\delta)\frac{w}{mh}\rho^m$
-- statement:
--   Fix $h>0$, $p>0$, $w>0$ and $\delta>0$, and let $\rho=p/(p+h)$. For every sufficiently large shelf life $m$ there is a demand distribution, nonnegative and with finite mean, for which $C^*>0$ and
--
--   $$\frac{C_1}{C^*}-1\ \ge\ (1-\delta)\,\frac{w}{mh}\,\rho^m ,$$
--
--   where $C_1$ is the best base-stock cost and $C^*$ the unrestricted optimum. This is the lower bound in eq. (12) of Theorem 2 of the source paper, $\liminf_m\frac m{\rho^m}\sup_D(C_1/C^*-1)\ge w/h$. The paper uses the three-point laws with values $1$, $v=(1-\epsilon)/(m\epsilon)$ and $0$, with probabilities $1-q$, $q\epsilon$ and $q(1-\epsilon)$, where $(p+h)(\rho-q)=w(1-q)q^m$. Under such a law every fixed target pays at least $L_m+w\alpha^2q^m\epsilon v\sum_{\ell\le\sqrt m}\ell[q(1-\epsilon)]^\ell$, with $\alpha=1-q$ and $L_m=B+w\alpha q^m\epsilon$, while the adaptive rule that orders up to $\min\{1,\max\{1-kv,I_t+v\}\}$ costs at most $L_m+o(q^m/m)$; letting $\epsilon\downarrow0$ gives the constant $w/h$.
--
--   **Formalization Note** The ratio is `(menuCost μ m h p w 1 / optCost μ m h p w).toReal`, $C^*>0$ is stated as `optCost μ m h p w ≠ 0`, and "every sufficiently large $m$" is `∀ᶠ m in atTop`.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, arXiv:2612.23335 (https://arxiv.org/abs/2612.23335), Section 4.2, Theorem 2, eq. (12), p. 13; proof in Online Appendix B.3, Steps 3 and 4, pp. ec17-ec19.

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem shelf_life_lower_bound (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 < w)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
      Integrable id μ ∧ optCost μ m h p w ≠ 0 ∧
      (1 - δ) * (w / (m * h) * (p / (p + h)) ^ m)
        ≤ (menuCost μ m h p w 1 / optCost μ m h p w).toReal - 1 := by sorry

end PerishableInventory
