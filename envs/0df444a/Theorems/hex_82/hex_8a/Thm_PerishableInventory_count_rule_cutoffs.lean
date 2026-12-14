-- Prove2me | Theorems.hex_82.hex_8a.Thm_PerishableInventory_count_rule_cutoffs
-- name    : PerishableInventory.count_rule_cutoffs
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:27.184569+00:00
-- url     : https://prove2.me/theorems/828a7465-cc89-5d29-a846-b80abd942c64
-- title:
--   Section 4.5: the cutoffs of the count-based rule are ordered, and crossing a cutoff can raise the fresh order
-- statement:
--   Let daily demands $D_1,D_2,\dots$ be i.i.d. with law $\mu$, nonnegative, with finite mean, let the shelf life be $m\ge2$ and the costs $h>0$, $p>0$, $w\ge0$. Write $g(r)=h\,\mathbb E(r-D)^++p\,\mathbb E(D-r)^+$ and $D_{1:k}=D_1+\dots+D_k$, and, at an on-hand count $x$, score a target $r$ by
--
--   $$L_x(r)=g(r)+w\,\mathbb E(r-T_x)^+,\qquad T_x=D_m+\max\{x,D_{1:m-1}\}$$
--
--   (eq. (15)). For a real $s$, a spacing $\Delta\ge0$ and $K\ge1$, let $r_j=s+2j\Delta/(2K-1)$. Then:
--
--   1. For every $x\ge0$ and $1\le i\le j\le K-1$, $L_x(r_i)-L_x(r_{i-1})\le L_x(r_j)-L_x(r_{j-1})$: the score differences increase weakly with the level.
--   2. For $1\le i\le j\le K-1$, $\{x\ge0:L_x(r_j)<L_x(r_{j-1})\}\subseteq\{x\ge0:L_x(r_i)<L_x(r_{i-1})\}$. Hence the cutoffs $t_j=\inf\{x\ge0:L_x(r_j)<L_x(r_{j-1})\}$, with $t_j=\infty$ if the set is empty, satisfy $t_1\le\dots\le t_{K-1}$.
--   3. Let $\pi_2$ be the two-target rule, with targets $s$ and $s+2\Delta/3$ and cutoff $t_1$. If $0\le x<x'$, $\pi_2$ chooses $s$ at count $x$ and $s+2\Delta/3$ at count $x'$, $x'-x<2\Delta/3$, and $x'<s+2\Delta/3$, then the fresh order rises: $(s-x)^+<(s+2\Delta/3-x')^+$.
--
--   Claim 2 is the statement in Section 4.5 that the cutoffs are ordered, which Step 1 of the proof of Proposition 5 derives from the convexity of $L_x$ and the equal spacing of the levels, as in claim 1. Claim 3 formalizes the remark that, under the two-target rule, a small increase in carryover can move the count across the cutoff, and if the shelf is then further below its new target than it was below the old one, the fresh order rises too.
--
--   **Formalization Note** Demands are those of a demand environment, numbered from $0$, so $D_{1:m-1}$ is $D_0+\dots+D_{m-2}$ and $D_m$ is $D_{m-1}$. $L_x(r)$ is `onHandScore`, $r_j$ is `countLevel s Δ K j`, and $\pi_2$ is `countRule` with $K=2$, all from `perishable_inventory_onhand`. Claims 1 and 2 hold for every starting level $s$ and spacing $\Delta\ge0$, not only for $s_*$ and $\Delta=\beta/H$ of Proposition 5; claim 2 is stated as the inclusion of the sets that define the cutoffs, which orders their infima. Claim 3 is conditional, with $x'-x<2\Delta/3$ expressing that the shelf is further below the new target than it was below the old one: it shows that the fresh order rises whenever such a crossing occurs, but not that a crossing occurs for a particular demand law, and its conclusion follows from its last two conditions alone.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper (manuscript of Dec 2026, not yet posted), Section 4.5, the paragraph after eq. (15) (the cutoffs are ordered, t_1 <= ... <= t_{K-1}) and the paragraph after eq. (14) (under the two-target rule the fresh order can rise with carryover); Online Appendix B.7, Step 1 of the proof of Proposition 5.

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace PerishableInventory

theorem count_rule_cutoffs (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 2 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (s Δ : ℝ) (hΔ : 0 ≤ Δ) (K : ℕ) (hK : 1 ≤ K) :
    (∀ x, 0 ≤ x → ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ K - 1 →
      onHandScore S m h p w x (countLevel s Δ K i) - onHandScore S m h p w x (countLevel s Δ K (i - 1))
        ≤ onHandScore S m h p w x (countLevel s Δ K j) -
          onHandScore S m h p w x (countLevel s Δ K (j - 1))) ∧
    (∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ K - 1 →
      {x : ℝ | 0 ≤ x ∧ onHandScore S m h p w x (countLevel s Δ K j) <
          onHandScore S m h p w x (countLevel s Δ K (j - 1))} ⊆
        {x : ℝ | 0 ≤ x ∧ onHandScore S m h p w x (countLevel s Δ K i) <
          onHandScore S m h p w x (countLevel s Δ K (i - 1))}) ∧
    (∀ x x' : ℝ, 0 ≤ x → x < x' → countRule S m h p w s Δ 2 x = s →
      countRule S m h p w s Δ 2 x' = s + 2 * Δ / 3 → x' - x < 2 * Δ / 3 →
      x' < s + 2 * Δ / 3 →
      max 0 (s - x) < max 0 (s + 2 * Δ / 3 - x')) := by sorry

end PerishableInventory
