-- Prove2me | Theorems.hex_b4.hex_8c.Thm_AutobidInapprox_two_bidder_exact_ros
-- name    : AutobidInapprox.two_bidder_exact_ros
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:16:48.551785+00:00
-- url     : https://prove2.me/theorems/b48c164f-3972-5a5c-9a05-844352cb28c8
-- title:
--   Non-contested items need no RoS slack ($\beta=0$)
-- statement:
--   This theorem shows that on a non-contested item the RoS constraints of Definition 4.1 hold exactly, with no slack.
--
--   Two autobidders compete for a single item. Autobidder $0$ values it at $a>0$ and autobidder $1$ at $b>0$; the multiplier cap is $M\ge1$ and there is no reserve price. Call the item **non-contested** if
--   $$
--   M b < a \qquad\text{or}\qquad M a < b,
--   $$
--   i.e. one autobidder outbids the other even when bidding with multiplier $1$ against multiplier $M$.
--
--   **Statement.** If the item is non-contested, then every sequence $(\boldsymbol m^{(t)},\boldsymbol x^{(t)})_{t=1}^T$, $T\ge1$, satisfying Items 1-3 of Definition 4.1 (multipliers in $[1,M]$, only top bidders win, second-price payments, full allocation) also satisfies the time-average RoS constraints with $\beta = 0$:
--   $$
--   \frac1T\sum_{t=1}^T x^{(t)}_{i}\, v_i \;\ge\; \frac1T\sum_{t=1}^T x^{(t)}_{i}\, p^{(t)}_i \qquad (i = 0,1).
--   $$
--
--   By the companion result on safe multipliers for two autobidders, a pacing-dominated interval exists for both autobidders exactly when the item is non-contested. In that situation the additive $O(1/T)$ slack of Lemma 4.8 is not needed at all: the weaker autobidder never wins, and the stronger one always pays less than its value.
--
--   **Formalization Note** The instance is `Instance.mk (fun i _ => ![a, b] i) M (fun _ => 0) (fun _ _ => 0) : Instance (Fin 2) (Fin 1)`; Items 1-3 are `IsAuctionSeq T m x` and the conclusion is `IsSecondPriceSeq T 0 m x`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definition 4.1 (pp. 18-19); proof of Lemma 4.8 (p. 33); Definition 4.6 (p. 20)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Non-contested items need no RoS slack** (arXiv:2602.09110v1, Definition 4.1 and the proof of
Lemma 4.8, p. 33: an item obtained by a pacing undominated autobidder is priced at most its value).
Two autobidders compete for a single item, valued `a > 0` and `b > 0`, with cap `M ≥ 1`. If the item
is not contested, i.e. `M b < a` or `M a < b`, then every sequence satisfying Items 1-3 of
Definition 4.1 for `T ≥ 1` rounds also satisfies the exact (`β = 0`) time-average RoS constraints:
the winner always pays less than its value. -/
theorem two_bidder_exact_ros (a b M : ℝ) (ha : 0 < a) (hb : 0 < b) (hM : 1 ≤ M)
    (hnc : M * b < a ∨ M * a < b) (T : ℕ) (hT : 1 ≤ T) (m : ℕ → Fin 2 → ℝ)
    (x : ℕ → Fin 2 → Fin 1 → ℝ)
    (hseq : (Instance.mk (fun i _ => ![a, b] i) M (fun _ => 0) (fun _ _ => 0) :
      Instance (Fin 2) (Fin 1)).IsAuctionSeq T m x) :
    (Instance.mk (fun i _ => ![a, b] i) M (fun _ => 0) (fun _ _ => 0) :
      Instance (Fin 2) (Fin 1)).IsSecondPriceSeq T 0 m x := by
  sorry

end AutobidInapprox
