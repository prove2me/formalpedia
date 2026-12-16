-- Prove2me | Theorems.hex_d1.hex_f6.Thm_PerishableInventory_two_target_remaining_saving
-- name    : PerishableInventory.two_target_remaining_saving
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-13T22:12:52.586304+00:00
-- url     : https://prove2.me/theorems/d1f6f866-b1f9-5585-b458-cb2db669792b
-- title:
--   Eq. (17) (remaining saving after two targets)
-- statement:
--   Under the assumptions and notation of Proposition 5, let daily demands be i.i.d. with law $\mu$, nonnegative, with finite mean and a density bounded by $M$, let $m\ge2$, $h>0$, $p>0$, $w\ge0$, let $s_*\in[0,z^*]$ be a best fixed target, $C(s_*)=C_1$, and let $\beta$, $\lambda$, $H$, $\Delta$ and $G$ be as defined there. Let $\pi_2$ be the two-target rule, which starts from an empty store and orders up to $s_*$, or up to $s_*+2\Delta/3$ when the on-hand count strictly exceeds the cutoff $t_1=\inf\{x\ge0:L_x(s_*+2\Delta/3)<L_x(s_*)\}$. Let $B=g(z^*)$ be the newsvendor cost, $C^*$ the unrestricted optimum, and $x_\star\in(0,1)$ the solution of $e(1-x)x^{x/(1-x)}=1$. Then
--
--   $$0\ \le\ C(\pi_2)-C^*\ \le\ x_\star\,(C_1-B)-\frac{8G}{9}.$$
--
--   This is eq. (18) of the source paper. With the two-target rule in place, the right-hand side bounds the remaining saving per period from observing all ages and allowing any order quantity, and it can be computed from the demand distribution, the costs and the best fixed target without computing $C^*$.
--
--   **Formalization Note** As in Proposition 5, $\beta$, $\lambda$, $H$, $\Delta$ and $G$ are passed with their defining equations, and $x_\star$ enters as a real $x\in(0,1)$ with $e(1-x)x^{x/(1-x)}=1$, as in Theorem 1. Average costs take values in $[0,\infty]$, so the two inequalities are stated as $C^*\le C(\pi_2)$ and $C(\pi_2)+\frac89G\le C^*+x\,(C_1-B)$, where $C_1-B$ is truncated subtraction in $[0,\infty]$, which loses nothing because $B\le C^*\le C_1$. The rule $\pi_2$ is `countRule` with $K=2$, run through `onHandTarget`.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, arXiv:2612.23335 (https://arxiv.org/abs/2612.23335), Section 4.5, eq. (18) and the sentences around it, after Proposition 5 (Savings from Using the On-Hand Count), p. 21; x_star is the constant of Theorem 1.

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem two_target_remaining_saving (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (M : ℝ)
    (hM : ∀ a b : ℝ, a ≤ b → (μ (Set.Ioc a b)).toReal ≤ M * (b - a))
    (m : ℕ) (hm : 2 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w)
    (S : DemandEnv μ) (sStar : ℝ) (hs : sStar ∈ Set.Icc 0 (nvTarget μ h p))
    (hbest : avgCost S m h p w (fun _ _ => sStar) = menuCost μ m h p w 1)
    (β lam H Δ G : ℝ)
    (hβ : β = p - (p + h) * (μ (Set.Iic sStar)).toReal)
    (hlam : lam = w * (S.P {ω | ∑ j ∈ Finset.range (m - 1), S.D j ω ≤ nvTarget μ h p}).toReal)
    (hH : H = (p + h + lam) * M) (hΔ : Δ = β / H)
    (hG : G = if 0 < lam then
      (S.P {ω | nvTarget μ h p ≤ ∑ j ∈ Finset.range (m - 1), S.D j ω}).toReal * β ^ 3 /
        (6 * lam * H) else 0)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hψ : Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) = 1) :
    optCost μ m h p w ≤ avgCost S m h p w (fun t ω => onHandTarget m
        (countRule S m h p w sStar Δ 2) (fun i => S.D i ω) t) ∧
      avgCost S m h p w (fun t ω => onHandTarget m
          (countRule S m h p w sStar Δ 2) (fun i => S.D i ω) t) + ENNReal.ofReal (8 / 9 * G)
        ≤ optCost μ m h p w +
          ENNReal.ofReal x * (menuCost μ m h p w 1 - ENNReal.ofReal (nvCost μ h p)) := by sorry

end PerishableInventory
