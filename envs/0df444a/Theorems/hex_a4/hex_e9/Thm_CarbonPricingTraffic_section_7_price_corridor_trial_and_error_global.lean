-- Prove2me | Theorems.hex_a4.hex_e9.Thm_CarbonPricingTraffic_section_7_price_corridor_trial_and_error_global
-- name    : CarbonPricingTraffic.section_7_price_corridor_trial_and_error_global
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:36:36.805995+00:00
-- url     : https://prove2.me/theorems/a4e90270-1820-5db1-b176-d5cf1ab0641d
-- title:
--   Corridor trial-and-error pricing converges from any start
-- statement:
--   This result shows that single-pollutant trial-and-error pricing in a credit market with a price floor and ceiling converges to a corridor-equilibrium price from every starting price in the corridor.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). Consider a single pollutant with constant per-unit emission factors $g\in\mathbb R^P$, total emissions $G(z)=\sum_pg_pz_p$, and $K=\sum_pg_p^2$. For every price $t\ge0$, let $x(t)\in\mathrm{WE}(\tau+tg)$ be a Wardrop equilibrium.
--
--   Let $B$ be a budget. Define two threshold prices:
--
--   - $m$ is the least $t\ge0$ such that every equilibrium at price $t$ meets the budget;
--   - $M$ is the least upper bound of $\{t\ge0:\ G(y)\ge B\text{ for some }y\in\mathrm{WE}(\tau+tg)\}\cup\{0\}$.
--
--   Let $0\le\ell\le h$ be a price corridor, and let $\alpha>0$ satisfy $\alpha K\le\mu$. Start at any $\lambda^0\in[\ell,h]$ and run the clamped update
--   $$\lambda^{k+1}=\min\bigl\{h,\ \max\{\ell,\ \lambda^k+\alpha\,(G(x(\lambda^k))-B)\}\bigr\}.$$
--   Then $\lambda^k$ converges to a limit $L$ with
--   $$\min\{h,\max\{\ell,m\}\}\ \le\ L\ \le\ \min\{h,\max\{\ell,M\}\},\qquad \ell\le L\le h.$$
--   Moreover $(L,x(L))$ is a corridor equilibrium:
--
--   1. $G(x(L))\ge B$ if $L>\ell$;
--   2. $G(x(L))\le B$ if $L<h$.
--
--   Hence the regulator does not need to know where the corridor-equilibrium prices lie: any starting price in the corridor works.
--
--   **Formalization Note.** The thresholds are given by `IsLeast` and `IsLUB`, as in the unconstrained global result. The Wardrop sets are `N.WE1 τ g t` and emissions are `N.G1 g`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Single-pollutant clamped trial-and-error pricing (`α‖g‖² ≤ μ`) converges from any start in the corridor `[lo, hi]` to a corridor-equilibrium price `L` between `min hi (max lo m)` and `min hi (max lo Mx)`. -/
theorem section_7_price_corridor_trial_and_error_global (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B α : ℝ) (hα : 0 < α) (hαK : α * ∑ ip, g ip ^ 2 ≤ μ)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (m : ℝ) (hm : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ B} m)
    (Mx : ℝ)
    (hMx : IsLUB ({t : ℝ | 0 ≤ t ∧ ∃ y ∈ N.WE1 τ g t, B ≤ N.G1 g y} ∪ {0}) Mx)
    (lo hi : ℝ) (hlo : 0 ≤ lo) (hlohi : lo ≤ hi)
    (Λ : ℝ) (hΛ : lo ≤ Λ ∧ Λ ≤ hi) (lam : ℕ → ℝ) (h0 : lam 0 = Λ)
    (hstep : ∀ k, lam (k + 1) = min hi (max lo (lam k + α * (N.G1 g (xs (lam k)) - B)))) :
    ∃ L : ℝ, Filter.Tendsto lam Filter.atTop (nhds L) ∧
      min hi (max lo m) ≤ L ∧ L ≤ min hi (max lo Mx) ∧ lo ≤ L ∧ L ≤ hi ∧
      (lo < L → B ≤ N.G1 g (xs L)) ∧ (L < hi → N.G1 g (xs L) ≤ B) := by sorry

end CarbonPricingTraffic
