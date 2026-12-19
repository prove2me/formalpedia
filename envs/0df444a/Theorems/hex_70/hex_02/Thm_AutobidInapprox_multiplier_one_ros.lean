-- Prove2me | Theorems.hex_70.hex_02.Thm_AutobidInapprox_multiplier_one_ros
-- name    : AutobidInapprox.multiplier_one_ros
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:56:17.901423+00:00
-- url     : https://prove2.me/theorems/7002ea24-6bbe-54e6-b55a-05dc744af72a
-- title:
--   Multiplier $1$ always satisfies the RoS constraint
-- statement:
--   On p. 6 the paper motivates responsive learning sequences with the remark that "an autobidder always selecting a safe multiplier of $1$ is guaranteed to satisfy the RoS constraint in each round". This theorem states that remark for an arbitrary instance and arbitrary multipliers of the other autobidders.
--
--   Let $v_{ij}\ge0$. Consider rounds $t=1,\dots,T$ with multipliers $\boldsymbol m^{(t)}$ and allocations $x^{(t)}\ge0$ such that autobidder $i$ only receives positive fractions of items on which it has a highest bid. If $m^{(t)}_i=1$ in every round, then in every round
--
--   $$
--   \sum_j x^{(t)}_{ij}\,p^{(t)}_j\ \le\ \sum_j x^{(t)}_{ij}\,v_{ij},\qquad p^{(t)}_j=\max\Bigl(0,\max_{o\ne i}m^{(t)}_o v_{oj}\Bigr),
--   $$
--
--   and hence the time-average RoS constraint of $i$ holds exactly (with $\beta=0$).
--
--   Multiplier $1$ is thus always RoS-safe. As the paper notes, it violates maximal pacing, which is why Definition 4.7 adds the responsiveness requirement (Item 3).
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Section 1.1, p. 4 (PDF p. 6), paragraph before Theorem 1.8: 'an autobidder always selecting a safe multiplier of 1 is guaranteed to satisfy the RoS constraint in each round'.

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox
theorem multiplier_one_ros {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hv : ∀ i j, 0 ≤ I.val i j) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (i : N) (T : ℕ)
    (h1 : ∀ t ∈ Finset.Icc 1 T, m t i = 1)
    (hx : ∀ t ∈ Finset.Icc 1 T, ∀ j, 0 ≤ x t i j)
    (htop : ∀ t ∈ Finset.Icc 1 T, ∀ j, 0 < x t i j → I.IsTopBid (m t) i j) :
    (∀ t ∈ Finset.Icc 1 T,
      ∑ j, x t i j * I.highestOther (m t) i j ≤ ∑ j, x t i j * I.val i j) ∧
    ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j ≤
      ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j := by
  sorry
end AutobidInapprox
