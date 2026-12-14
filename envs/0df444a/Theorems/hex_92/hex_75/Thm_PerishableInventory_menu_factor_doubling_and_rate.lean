-- Prove2me | Theorems.hex_92.hex_75.Thm_PerishableInventory_menu_factor_doubling_and_rate
-- name    : PerishableInventory.menu_factor_doubling_and_rate
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-11-25T02:22:08.286944+00:00
-- url     : https://prove2.me/theorems/92754be3-1d57-4071-a679-6beb12d164b4
-- title:
--   Section 5: how the factor $R_K(m)$ improves as levels are added
-- statement:
--   For every shelf life $m\ge2$, the factor of Theorem 4,
--   $$\Gamma_K(m)=\frac{m-1}{\omega_K}\log\!\left(\frac{m-1}{m-e^{\omega_K}}\right),\qquad{\omega_K}=\frac{\log m}{K},$$
--   satisfies, for every number of levels $K\ge2$:
--
--   1. **Doubling.** Doubling the number of levels at least halves $\Gamma_K(m)-1$: $\Gamma_{2K}(m)-1\le\bigl(\Gamma_K(m)-1\bigr)/2$.
--   2. **Diminishing reductions.** $\Gamma_{K+1}(m)\le \Gamma_K(m)$, and the successive reductions decrease weakly: $\Gamma_{K+1}(m)-\Gamma_{K+2}(m)\le \Gamma_K(m)-\Gamma_{K+1}(m)$.
--   3. **Rate.** As $K\to\infty$,
--   $$\Gamma_K(m)-1\sim\frac{m\log m}{2(m-1)K}.$$
--
--   By Theorem 4, $\Gamma_K(m)-1$ bounds the extra cost above the optimum relative to $C^*-B$, so these statements describe how the guarantee improves as levels are added. The paper derives them from $\Gamma_K(m)-1=\frac1{\omega_K}\int_0^{\omega_K} f(a)\,da$ with $f(a)=m(e^a-1)/(m-e^a)$, which is increasing and convex with $f(0)=0$; in particular $\Gamma_K(m)-1$ is convex in $K$.
--
--   **Formalization Note** $\Gamma_K(m)$ is `menuFactor m K`. For $K\ge2$ one has $m-e^{\omega_K}=m-m^{1/K}>0$, so $\Gamma_K(m)$ is well defined. Convexity in $K$ is stated through its consequence used in the paper, item 2, for integer $K$. The rate is stated as $K\,(\Gamma_K(m)-1)\to m\log m/(2(m-1))$.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 5, discussion after Theorem 4, pp. 22-23; Introduction, p. 3.

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem menu_factor_doubling_and_rate (m : ℕ) (hm : 2 ≤ m) :
    (∀ K : ℕ, 2 ≤ K → menuFactor m (2 * K) - 1 ≤ (menuFactor m K - 1) / 2) ∧
      (∀ K : ℕ, 2 ≤ K → menuFactor m (K + 1) ≤ menuFactor m K) ∧
      (∀ K : ℕ, 2 ≤ K →
        menuFactor m (K + 1) - menuFactor m (K + 2) ≤ menuFactor m K - menuFactor m (K + 1)) ∧
      Tendsto (fun K : ℕ => (K : ℝ) * (menuFactor m K - 1)) atTop
        (nhds ((m : ℝ) * Real.log m / (2 * ((m : ℝ) - 1)))) := by sorry

end PerishableInventory
