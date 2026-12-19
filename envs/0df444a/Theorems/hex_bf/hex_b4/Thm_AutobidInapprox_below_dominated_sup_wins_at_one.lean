-- Prove2me | Theorems.hex_bf.hex_b4.Thm_AutobidInapprox_below_dominated_sup_wins_at_one
-- name    : AutobidInapprox.below_dominated_sup_wins_at_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:37:40.308194+00:00
-- url     : https://prove2.me/theorems/bfb4f04c-bf8f-5227-ba25-184cd4c69c41
-- title:
--   Multipliers below the pacing-dominated supremum pay at most value (Lemma 4.8 step)
-- statement:
--   This is the step in the proof of Lemma 4.8 that bounds the payment of an autobidder using its safe multiplier: "the price of any fraction of an item obtained under $m_{\mathrm{safe}}$ is at most its value for it, since the item would also be won under a multiplier $1$". Here it is stated for every multiplier strictly below the supremum of the pacing-dominated range.
--
--   Let $i$ be an autobidder and let
--
--   $$
--   \bar m_i=\sup\{m\ge1:\ [1,m]\text{ is pacing dominated for } i\}\qquad(\text{Definition 4.6}).
--   $$
--
--   Let $1\le m_i<\bar m_i$, let the other multipliers satisfy $m_o\in[1,M]$, and suppose that $i$ has a highest bid $m_i v_{ij}$ on item $j$. Then every other autobidder's bid is strictly below $i$'s **value**:
--
--   $$
--   m_o\,v_{oj}<v_{ij}\quad\text{for all } o\neq i,\qquad\text{hence}\qquad p_j=\max_{o\ne i} m_o v_{oj}\le v_{ij}.
--   $$
--
--   Since $m_{\mathrm{safe},i}=(1-\mu)\bar m_i<\bar m_i$ whenever $\bar m_i>0$ and $\mu>0$, the statement covers the safe multiplier of Definition 4.7, Item 2. It also covers every multiplier up to $(1+\mu/2)\,m_{\mathrm{safe},i}$ when $\mu<1$, which is the range used in [responsive_welfare_near_opt](p2m:theorem/10b390b9-5a02-5bbd-acbc-2d22259ed2d1). Rounds in which every autobidder bids in this range therefore satisfy the RoS constraints exactly and allocate every item efficiently.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, proof of Lemma 4.8 (p. 33, PDF p. 36: 'the price of any fraction of an item obtained under m_safe is at most its value for it, since the item would also be won under a multiplier 1'), with Definition 4.6 (p. 20).

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox
theorem below_dominated_sup_wins_at_one {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hv : ∀ i j, 0 ≤ I.val i j) (i : N) (m : N → ℝ) (hm1 : 1 ≤ m i)
    (hlt : m i < sSup {mi : ℝ | 1 ≤ mi ∧ I.PacingDominated i mi})
    (hm : ∀ o, o ≠ i → 1 ≤ m o ∧ m o ≤ I.M) (j : S) (htop : I.IsTopBid m i j) :
    (∀ o, o ≠ i → m o * I.val o j < I.val i j) ∧ I.highestOther m i j ≤ I.val i j := by sorry
end AutobidInapprox
