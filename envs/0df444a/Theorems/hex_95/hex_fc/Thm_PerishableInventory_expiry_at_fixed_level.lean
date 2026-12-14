-- Prove2me | Theorems.hex_95.hex_fc.Thm_PerishableInventory_expiry_at_fixed_level
-- name    : PerishableInventory.expiry_at_fixed_level
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-11-25T01:46:51.044093+00:00
-- url     : https://prove2.me/theorems/95fcec9a-3399-4073-add4-e294c1a6144a
-- title:
--   Lemma 1 (expiry at a fixed level)
-- statement:
--   Let the daily demands be i.i.d. with law $\mu$, nonnegative and with finite mean, let the shelf life be $m\ge1$, let $h>0$ and $p>0$, and let $z^*=\inf\{y\ge0:\mathbb P(D\le y)\ge p/(p+h)\}$ be the newsvendor target. Consider a **stationary admissible policy**: on a two-sided sequence of periods $t\in\mathbb Z$, demands $D_t$ that are i.i.d. with law $\mu$, each revealed after the order of period $t$ and independent of everything known when that order is placed; a stock-by-age process and targets chosen from that information; FIFO dynamics with lost sales in every period; and a joint law of stocks, targets and demands that does not change under time shifts. Let $Y_t$ be its stock after ordering, and suppose $0\le Y_t\le z^*$ in every period. Let $V$ be its expected expiry per period, and for a fixed target $s$ let $P_n(s)$ be the largest total surplus of disjoint complete lifetime windows in $n$ periods when every target equals $s$ (eq. (1)).
--
--   Then, for every $s\in[0,z^*]$:
--
--   1. if $W(s)=\lim_{n\to\infty}\mathbb E P_n(s)/n$, then
--   $$W(s)\,\mathbb P(Y_0\ge s)\le V;$$
--   2. for every block length $L\ge m$,
--   $$\frac{\mathbb E P_L(s)}{L}\,\mathbb P(Y_0\ge s)\le V.$$
--
--   In words, a policy that holds at least $s$ units in a fraction $u$ of periods expires, on average, at least $u$ times the expiry $W(s)$ of the base stock $s$, whatever ages it tracks and however it uses them. In an earlier version of the paper, this bound was the key step in the proof of Theorem 1 with factor $e/(e-1)$ and, in its block form, of the block bound in the item `fixed_block_guarantee`.
--
--   **Formalization Note** A stationary admissible policy is the structure `StationaryPolicy μ m` in `perishable_inventory_stationary`: a filtration indexed by $\mathbb Z$, demands $D_t$ that are $\mathcal F_{t+1}$-measurable with law $\mu$ and independent of $\mathcal F_t$, stock and target processes adapted to $(\mathcal F_t)$ that satisfy the FIFO dynamics of `perishable_inventory_dynamics`, and invariance of the joint law of $(x_t,y_t,D_t)_{t\in\mathbb Z}$ under every shift. $Y_t$ is `π.stock t`, $V$ is `π.meanExpiry` $=\mathbb E E_0$, and $\mathbb E P_n(s)$ uses the demands $D_0,\dots,D_{n-1}$ of the same environment. Part 1 is stated for every limit $W$ of $\mathbb E P_n(s)/n$; the limit exists by Proposition 1. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and $h>0$, $p>0$; these are the standing assumptions of Section 3 of the paper.
--
--   In the current version of the paper, this result is inequality (5) of Section 4, the case $r=s$ of Lemma B.1 (Expiry at and Above a Fixed Level) in Online Appendix B.1; see the item `expiry_at_and_above_fixed_level`. The item title keeps an earlier number.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 4, inequality (5), p. 10, the case r = s of Lemma B.1 (Expiry at and Above a Fixed Level), stated in Online Appendix B.1, p. ec6, and proved on pp. ec6-ec9; stationary policies as in Section 3.2 and Lemma 1, pp. 8-9.

import Mathlib
import Definitions.hex_52.hex_87.Def_perishable_inventory_stationary

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem expiry_at_fixed_level (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p : ℝ) (hh : 0 < h) (hp : 0 < p)
    (π : StationaryPolicy μ m)
    (hY : ∀ t ω, 0 ≤ π.stock t ω ∧ π.stock t ω ≤ nvTarget μ h p)
    (s : ℝ) (hs : 0 ≤ s) (hsz : s ≤ nvTarget μ h p) :
    (∀ W : ℝ,
        Tendsto (fun n : ℕ => (∫ ω, packing m n (fun k : ℕ => π.D (k : ℤ) ω) (fun _ => s) ∂π.P) / n)
          atTop (nhds W) →
        W * (π.P {ω | s ≤ π.stock 0 ω}).toReal ≤ π.meanExpiry) ∧
      ∀ L : ℕ, m ≤ L →
        (∫ ω, packing m L (fun k : ℕ => π.D (k : ℤ) ω) (fun _ => s) ∂π.P) / L *
            (π.P {ω | s ≤ π.stock 0 ω}).toReal ≤ π.meanExpiry := by sorry

end PerishableInventory
