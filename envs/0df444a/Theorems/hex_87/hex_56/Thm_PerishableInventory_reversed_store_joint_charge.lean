-- Prove2me | Theorems.hex_87.hex_56.Thm_PerishableInventory_reversed_store_joint_charge
-- name    : PerishableInventory.reversed_store_joint_charge
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-13T18:50:07.33745+00:00
-- url     : https://prove2.me/theorems/8756ae0c-677a-559c-ae5d-98bff7408851
-- title:
--   Eq. (B.3): the pathwise joint charge of the reversed store
-- statement:
--   Fix $m\ge1$, a block length $L\ge m$, nonnegative demands $d_0,\dots,d_{L-1}$, expiries $E_t\ge0$, stocks $Y_t$ and targets $0\le s\le r$, and suppose that $Y_i-(d_i+\cdots+d_{i+m-1})\le E_i+\cdots+E_{i+m-1}$ whenever $i+m\le L$. Let $R_t(s)$ be the expiry on date $t$ of a store that starts empty, orders up to $s$ every period and serves $d_{L-1},\dots,d_0$ in this order, that is, $R_t=P_{t:L}(s)-P_{t+1:L}(s)$, where $P_{t:L}(s)$ is the largest total surplus of disjoint complete lifetime windows within dates $t,\dots,L-1$, and let $M_t$ be its right derivative in $s$, the mark of date $t$. Then
--
--   $$\sum_{t<L}\Big[R_t\,\mathbf 1_{\{Y_t\ge r\}}+M_t\min\{(Y_t-s)^+,r-s\}\Big]\ \le\ \sum_{t<L}E_t .$$
--
--   This is inequality (B.4), Steps 1 and 2 of the proof of Lemma B.1 in the source paper. The marks satisfy $M_t\in\{0,1\}$, any $m$ consecutive dates contain at most one mark, and a date with $R_t>0$ or $M_t=1$ starts a window whose reversed expiries sum to $s-Z_t$; selecting such windows from the left and charging each to the expiry in it gives the bound.
--
--   **Formalization Note** $R_t$ is `reversedFirstExpiry m (L - t) (fun i => d (t + i)) s` and $M_t$ is `reversedFirstMark m (L - t) (fun i => d (t + i)) s (s + 1)`, the right derivative because $s<s+1$ (both from `perishable_inventory_marks`). The window hypothesis is written with `Finset.Ico i (i + m)`.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, arXiv:2612.23335 (https://arxiv.org/abs/2612.23335), Online Appendix B.1, proof of Lemma B.1, Steps 1 and 2, eqs. (B.3) and (B.4), pp. ec6-ec8.

import Mathlib
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem reversed_store_joint_charge (m L : ℕ) (hm : 1 ≤ m) (hL : m ≤ L) (d Y E : ℕ → ℝ)
    (s r : ℝ) (hd : ∀ t, 0 ≤ d t) (hE : ∀ t, 0 ≤ E t) (hs : 0 ≤ s) (hsr : s ≤ r)
    (hwin : ∀ i, i + m ≤ L →
      Y i - ∑ j ∈ Finset.Ico i (i + m), d j ≤ ∑ j ∈ Finset.Ico i (i + m), E j) :
    ∑ t ∈ Finset.range L,
        (reversedFirstExpiry m (L - t) (fun i => d (t + i)) s * (if r ≤ Y t then 1 else 0) +
          reversedFirstMark m (L - t) (fun i => d (t + i)) s (s + 1) *
            min (max 0 (Y t - s)) (r - s))
      ≤ ∑ t ∈ Finset.range L, E t := by sorry

end PerishableInventory
