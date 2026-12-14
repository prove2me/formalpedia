-- Prove2me | Theorems.hex_90.hex_d1.Thm_PerishableInventory_expiry_at_and_above_fixed_level
-- name    : PerishableInventory.expiry_at_and_above_fixed_level
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-13T00:43:53.419772+00:00
-- url     : https://prove2.me/theorems/90d1e023-edec-540b-bb81-dcbe700e4f6e
-- title:
--   Lemma 2 (expiry at and above a fixed level)
-- statement:
--   Let the daily demands be i.i.d. with law $\mu$, nonnegative and with finite mean, let the shelf life be $m\ge1$, let $h>0$ and $p>0$, and let $z^*=\inf\{y\ge0:\mathbb P(D\le y)\ge p/(p+h)\}$ be the newsvendor target. Consider a **stationary admissible policy**, as in the item `expiry_at_fixed_level`, whose stock after ordering satisfies $0\le Y_t\le z^*$ in every period, and let $V$ be its expected expiry per period. Fix a block length $L\ge m$, let $k=L-m+1$ be the number of dates on which a complete lifetime window can start, and let
--
--   $$H_L(s)=\frac{\mathbb E P_L(s)}{k},$$
--
--   where $P_L(s)$ is the largest total surplus of disjoint complete lifetime windows in $L$ periods under the constant target $s$ (eq. (1)). Write $H'_{L,+}(s)$ for its right derivative. Then, for $0\le s\le r\le z^*$,
--
--   $$\frac Lk\,V\ \ge\ H_L(s)\,\mathbb P(Y_0\ge r)+H'_{L,+}(s)\,\mathbb E\min\{(Y_0-s)^+,\,r-s\}.$$
--
--   This is Lemma B.1 (Expiry at and Above a Fixed Level), eq. (B.1), in Online Appendix B.1; its case $r=s$ is inequality (5) of Section 4. The first term counts the expiry of a store that orders up to $s$ and faces the same block of demands in reverse order, on days when the policy holds at least $r$ units. The second counts how far the policy's stock rises above $s$, up to $r-s$ units, on marked dates, the dates on which a small increase in $s$ raises that store's expiry. Taking $r=s$ gives the item `expiry_at_fixed_level`. The lemma is the key step in the proof of Theorem 1.
--
--   **Formalization Note** The stationary policy is `StationaryPolicy μ m` in `perishable_inventory_stationary`; $Y_0$ is `π.stock 0` and $V$ is `π.meanExpiry`. The function $H_L$ is passed as `H` with its defining equation, using the demands $D_0,\dots,D_{L-1}$ of the same environment, and $H'_{L,+}(s)$ is `derivWithin H (Set.Ici s) s`, the derivative within $[s,\infty)$; since $H_L$ is convex, this is its right derivative. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and $h>0$, $p>0$; these are the standing assumptions of Section 3 of the paper.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Online Appendix B.1, Lemma B.1 (Expiry at and Above a Fixed Level), eq. (B.1), p. ec6; proof on pp. ec6-ec9; its case r = s is inequality (5) of Section 4, p. 10.

import Mathlib
import Definitions.hex_52.hex_87.Def_perishable_inventory_stationary

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem expiry_at_and_above_fixed_level (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p : ℝ)
    (hh : 0 < h) (hp : 0 < p) (π : StationaryPolicy μ m)
    (hY : ∀ t ω, 0 ≤ π.stock t ω ∧ π.stock t ω ≤ nvTarget μ h p)
    (L : ℕ) (hL : m ≤ L) (H : ℝ → ℝ)
    (hH : ∀ u : ℝ, H u =
      (∫ ω, packing m L (fun k : ℕ => π.D (k : ℤ) ω) (fun _ => u) ∂π.P) / ((L - m + 1 : ℕ) : ℝ))
    (s r : ℝ) (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ nvTarget μ h p) :
    H s * (π.P {ω | r ≤ π.stock 0 ω}).toReal +
        derivWithin H (Set.Ici s) s * (∫ ω, min (max 0 (π.stock 0 ω - s)) (r - s) ∂π.P)
      ≤ (L : ℝ) / ((L - m + 1 : ℕ) : ℝ) * π.meanExpiry := by sorry

end PerishableInventory
