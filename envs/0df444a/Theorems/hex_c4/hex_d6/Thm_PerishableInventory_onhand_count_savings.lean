-- Prove2me | Theorems.hex_c4.hex_d6.Thm_PerishableInventory_onhand_count_savings
-- name    : PerishableInventory.onhand_count_savings
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-13T21:50:03.524557+00:00
-- url     : https://prove2.me/theorems/c4d650e9-b9b1-5087-9f89-ab83f8c2f366
-- title:
--   Proposition 5 (savings from using the on-hand count)
-- statement:
--   Let daily demands $D_1,D_2,\dots$ be i.i.d. with law $\mu$, nonnegative, with finite mean, and with a density bounded by $M$, that is, $\mathbb P(a<D\le b)\le M(b-a)$ for all $a\le b$. Let the shelf life be $m\ge2$ and the costs $h>0$, $p>0$, $w\ge0$. Write $F$ for the distribution function of $D$, $g(r)=h\,\mathbb E(r-D)^++p\,\mathbb E(D-r)^+$, $z^*$ for the newsvendor target, $C(\pi)$ for the long-run average cost of a policy $\pi$ and $C(s)$ for that of the fixed target $s$, $C_1$ for the best base-stock cost, $C^*$ for the unrestricted optimum, and $D_{1:k}=D_1+\dots+D_k$. Let $s_*\in[0,z^*]$ be a best fixed target, $C(s_*)=C_1$, and set
--
--   $$\beta=p-(p+h)F(s_*),\qquad\lambda=w\,\mathbb P(D_{1:m-1}\le z^*),\qquad H=(p+h+\lambda)M,\qquad\Delta=\beta/H,$$
--
--   with $G=\mathbb P(D_{1:m-1}\ge z^*)\,\beta^3/(6\lambda H)$ if $\lambda>0$ and $G=0$ if $\lambda=0$.
--
--   At an on-hand count $x$, the inventory on hand before ordering, score a target $r$ by
--
--   $$L_x(r)=g(r)+w\,\mathbb E(r-T_x)^+,\qquad T_x=D_m+\max\{x,D_{1:m-1}\}.$$
--
--   For $K\ge1$, let $r_j=s_*+2j\Delta/(2K-1)$ for $j=0,\dots,K-1$, and let $t_j=\inf\{x\ge0:L_x(r_j)<L_x(r_{j-1})\}$ for $1\le j\le K-1$, with $t_j=\infty$ if the set is empty. The count-based rule $\pi_K$ starts from an empty store and, in each period, orders up to $r_j$, where $j$ is the number of cutoffs that the on-hand count strictly exceeds. The rule $\pi_\infty$ orders up to the smallest minimizer of $L_x$ over $[s_*,z^*]$. Then:
--
--   1. $C_1-C(\pi_\infty)\ge G$.
--   2. For every $K\ge1$, $$C_1-C(\pi_K)\ \ge\ \Big(1-\frac{1}{(2K-1)^2}\Big)G.$$
--   3. If $w>0$, then $C(\pi_2)<C_1$ if and only if $\mathbb P(D<z^*/m)>0$, and in that case $G>0$.
--   4. If $\lambda=0$, then $C(z^*)=C^*$.
--
--   This is Proposition 5 of the source paper, with the test (15), the rule (16) and the bound (17). It measures what a retailer saves over the best base stock by choosing its target from the count it already takes for ordering, without tracking ages: two targets and one cutoff guarantee $8/9$ of $G$, and the test decides exactly when they strictly improve on one target. Combined with Theorem 1 it bounds the remaining saving from observing all ages, eq. (18).
--
--   **Formalization Note** Demands are those of a demand environment (a filtration with each $D_t$ independent of the past), numbered from $0$, so $D_{1:m-1}$ is $D_0+\dots+D_{m-2}$ and $D_m$ is $D_{m-1}$. The density bound is $\mu((a,b])\le M(b-a)$. $C_1$ is `menuCost μ m h p w 1` and $C^*$ is `optCost μ m h p w`. The best fixed target is passed as a real $s_*\in[0,z^*]$ whose constant target has average cost $C_1$, and $\beta$, $\lambda$, $H$, $\Delta$ and $G$ are passed with their defining equations. The rules are `countRule` and `argminRule` from `perishable_inventory_onhand`, run through `onHandTarget`; the cutoff test $x>t_j$ is encoded as "some $y\in[0,x)$ has $L_y(r_j)<L_y(r_{j-1})$", which is equivalent. Average costs take values in $[0,\infty]$, so claims 1 and 2 are stated as $C(\pi_\infty)+G\le C_1$ and $C(\pi_K)+(1-(2K-1)^{-2})G\le C_1$.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, arXiv:2612.23335 (https://arxiv.org/abs/2612.23335), Section 4.5 (Choosing Among Targets Using On-Hand Inventory), eqs. (15) to (17) with the preset targets r_j and the inventory cutoffs, and Proposition 5 (Savings from Using the On-Hand Count), pp. 19-20; proof in Online Appendix B.7, pp. ec23-ec27.

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem onhand_count_savings (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (M : ℝ)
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
        (6 * lam * H) else 0) :
    avgCost S m h p w (fun t ω => onHandTarget m
        (argminRule S m h p w sStar (nvTarget μ h p)) (fun i => S.D i ω) t)
        + ENNReal.ofReal G ≤ menuCost μ m h p w 1 ∧
      (∀ K : ℕ, 1 ≤ K →
        avgCost S m h p w (fun t ω => onHandTarget m
            (countRule S m h p w sStar Δ K) (fun i => S.D i ω) t)
          + ENNReal.ofReal ((1 - 1 / (2 * (K : ℝ) - 1) ^ 2) * G) ≤ menuCost μ m h p w 1) ∧
      (0 < w →
        ((avgCost S m h p w (fun t ω => onHandTarget m
            (countRule S m h p w sStar Δ 2) (fun i => S.D i ω) t) < menuCost μ m h p w 1 ↔
          0 < μ (Set.Iio (nvTarget μ h p / m))) ∧
        (0 < μ (Set.Iio (nvTarget μ h p / m)) → 0 < G))) ∧
      (lam = 0 → avgCost S m h p w (fun _ _ => nvTarget μ h p) = optCost μ m h p w) := by sorry

end PerishableInventory
