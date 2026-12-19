-- Prove2me | Theorems.hex_b1.hex_37.Thm_AutobidInapprox_safe_round_ros
-- name    : AutobidInapprox.safe_round_ros
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:34:26.725573+00:00
-- url     : https://prove2.me/theorems/b1370bd7-f55f-5d33-9224-cb2fcbe41496
-- title:
--   Rounds played at the safe multiplier satisfy the RoS constraint
-- statement:
--   This is the key step in the proof of Lemma 4.8 (p. 34): in every round in which an autobidder plays its safe multiplier, "the price of any fraction of an item obtained under $m_{\rm safe}$ is at most its value, since the item would also be won under a multiplier 1".
--
--   Consider an autobidding instance with nonnegative values and multiplier cap $M$. Fix an autobidder $i$ and $\mu>0$, and suppose some interval $[1,\bar m]$ with $\bar m\ge 1$ is pacing dominated for $i$ (Definition 4.6). Then the safe multiplier
--   $$m_{{\rm safe},i}=(1-\mu)\sup\{\bar m\ge 1: [1,\bar m]\text{ is pacing dominated}\}$$
--   is meaningful. Let the multipliers satisfy $1\le m_i\le m_{{\rm safe},i}$ and $m_{i'}\in[1,M]$ for $i'\ne i$. Then:
--
--   1. on every item $j$ on which $i$ is a top bidder, the highest competing bid satisfies $p_{ij}=\max_{i'\ne i}m_{i'}v_{i'j}\le v_{ij}$;
--
--   2. consequently, for every allocation $x_{i\cdot}\ge 0$ that gives $i$ a positive amount only of items on which it is a top bidder,
--   $$\sum_j x_{ij}\,p_{ij}\ \le\ \sum_j x_{ij}\,v_{ij}.$$
--
--   In the proof of Lemma 4.8 this shows that rounds played at $m_{\rm safe}$ never decrease the cumulative RoS surplus. The time-average RoS constraint is then violated by at most one round's deficit, which is $O_T(1/T)$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Lemma 4.8, p. 34 ('for all these rounds the multiplier m_safe was selected, which belongs to a pacing dominated interval. This implies that the price of any fraction of an item obtained under m_safe is at most its value, since the item would also be won under a multiplier 1'); Definitions 4.6-4.7

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Rounds played at the safe multiplier satisfy RoS** (arXiv:2602.09110v1, proof of Lemma 4.8,
p. 34: "the price of any fraction of an item obtained under `m_safe` is at most its value, since the
item would also be won under a multiplier 1"). Let `μ > 0` and suppose some interval `[1, m]` with
`m ≥ 1` is pacing dominated for autobidder `i`. If `1 ≤ m_i ≤ m_{safe,i}`, the other multipliers lie
in `[1, M]` and values are nonnegative, then on every item `j` where `i` is a top bidder the highest
competing bid is at most `v_{ij}`; hence for any allocation `x ≥ 0` that gives `i` positive amounts
only of items where it is a top bidder, `Σ_j x_{ij} p_{ij} ≤ Σ_j x_{ij} v_{ij}`. -/
theorem safe_round_ros {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (μ : ℝ) (hμ : 0 < μ) (hv : ∀ i j, 0 ≤ I.val i j)
    (hne : ∃ mi, 1 ≤ mi ∧ I.PacingDominated i mi)
    (hm1 : 1 ≤ m i) (hmsafe : m i ≤ I.msafe μ i)
    (hothers : ∀ i', i' ≠ i → 1 ≤ m i' ∧ m i' ≤ I.M) :
    (∀ j, I.IsTopBid m i j → I.highestOther m i j ≤ I.val i j) ∧
      (∀ x : S → ℝ, (∀ j, 0 ≤ x j) → (∀ j, 0 < x j → I.IsTopBid m i j) →
        ∑ j, x j * I.highestOther m i j ≤ ∑ j, x j * I.val i j) := by
  sorry

end AutobidInapprox
