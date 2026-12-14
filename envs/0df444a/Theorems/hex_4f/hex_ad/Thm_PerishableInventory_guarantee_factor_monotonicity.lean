-- Prove2me | Theorems.hex_4f.hex_ad.Thm_PerishableInventory_guarantee_factor_monotonicity
-- name    : PerishableInventory.guarantee_factor_monotonicity
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:24.02285+00:00
-- url     : https://prove2.me/theorems/4fad827d-cc80-59ae-be5d-229aaa191f89
-- title:
--   Sections 4.1 and 4.3: the block factor of eq. (8) decreases to the constant of Theorem 1, and the last factor of eq. (12) increases to it
-- statement:
--   Let $\psi(x)=e(1-x)\,x^{x/(1-x)}$ for $0<x<1$ (eq. (4)), let $x_\star\in(0,1)$ solve $\psi(x_\star)=1$, and let $\gamma_\star=1/(1-x_\star)$, the constant of Theorem 1. Let $m\ge1$ be the shelf life and, for each block length $L\ge m$, let $x_L\in(0,1)$ solve $\psi(x_L)=k/L$, where $k=L-m+1$ is the number of dates on which a complete lifetime window can start in the block. Then:
--
--   1. The block factor $1/(1-x_L)$ of eq. (8) is nonincreasing in $L\ge m$.
--   2. If $m\ge2$, the block factor is strictly decreasing in $L\ge m$.
--   3. $1/(1-x_L)\to\gamma_\star$ as $L\to\infty$.
--   4. The function $a\mapsto(1+a)/(1+(1-x_\star)a)$ is strictly increasing on $[0,\infty)$.
--   5. $(1+a)/(1+(1-x_\star)a)\to\gamma_\star$ as $a\to\infty$.
--
--   Claims 1 to 3 are the statement in Section 4.1 that, as the block grows, $k/L$ approaches one and the factor of eq. (8) decreases to $\gamma_\star$, so the guarantee for the best base stock follows from the calculation on a finite block. Claims 4 and 5 are the statement in Section 4.3 that the last factor in eq. (12), $(mh+w)/(mh+(1-x_\star)w)$, which is the function above at $a=w/(mh)$, increases to $\gamma_\star$ as $w/(mh)$ grows.
--
--   **Formalization Note** The roots are passed as a sequence `x : ℕ → ℝ` with $0<x_L<1$ and $\psi(x_L)=(L-m+1)/L$ for every $L\ge m$ (values for $L<m$ are not used), and $x_\star$ as a real in $(0,1)$ with $\psi(x_\star)=1$; the power is `Real.rpow`. The item `fixed_root_facts` shows that each equation $\psi(x)=c$ with $0<c\le1$ has exactly one solution in $(0,1)$. For $m=1$, $k/L=1$ and every $x_L$ equals $x_\star$, so the factor is constant, which is why strict decrease (claim 2) requires $m\ge2$. The limits are `Tendsto` along `atTop`. Claims 4 and 5 are stated for the real variable $a$, without costs.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper (manuscript of Dec 2026, not yet posted), Section 4.1, the paragraph after eq. (8), where the factor decreases to gamma_star as the block grows, and Section 4.3, the paragraphs after Proposition 3 (Expiry Cost and Shelf Life), where the last factor in eq. (12) increases to gamma_star as w/(mh) grows; psi, x_star and gamma_star are those of eq. (4).

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace PerishableInventory

theorem guarantee_factor_monotonicity (m : ℕ) (hm : 1 ≤ m) (x : ℕ → ℝ)
    (hx : ∀ L, m ≤ L → 0 < x L ∧ x L < 1 ∧
      Real.exp 1 * (1 - x L) * x L ^ (x L / (1 - x L)) = ((L - m + 1 : ℕ) : ℝ) / L)
    (xs : ℝ) (hxs0 : 0 < xs) (hxs1 : xs < 1)
    (hψ : Real.exp 1 * (1 - xs) * xs ^ (xs / (1 - xs)) = 1) :
    (∀ L L', m ≤ L → L ≤ L' → 1 / (1 - x L') ≤ 1 / (1 - x L)) ∧
    (2 ≤ m → ∀ L L', m ≤ L → L < L' → 1 / (1 - x L') < 1 / (1 - x L)) ∧
    Tendsto (fun L => 1 / (1 - x L)) atTop (𝓝 (1 / (1 - xs))) ∧
    StrictMonoOn (fun a : ℝ => (1 + a) / (1 + (1 - xs) * a)) (Set.Ici 0) ∧
    Tendsto (fun a : ℝ => (1 + a) / (1 + (1 - xs) * a)) atTop (𝓝 (1 / (1 - xs))) := by sorry

end PerishableInventory
