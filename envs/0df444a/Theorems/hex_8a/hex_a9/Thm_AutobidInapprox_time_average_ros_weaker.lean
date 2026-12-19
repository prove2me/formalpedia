-- Prove2me | Theorems.hex_8a.hex_a9.Thm_AutobidInapprox_time_average_ros_weaker
-- name    : AutobidInapprox.time_average_ros_weaker
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:55:36.899482+00:00
-- url     : https://prove2.me/theorems/8aa915c8-35ea-514e-abf1-111c8110d5ec
-- title:
--   Time-average RoS (Definition 4.1) is strictly weaker than per-round RoS
-- statement:
--   Definition 4.1 requires the RoS constraint only on average over the $T$ rounds: for every autobidder $i$,
--
--   $$
--   \frac1T\sum_{t=1}^T\sum_j x^{(t)}_{ij}v_{ij}\ \ge\ \frac1T\sum_{t=1}^T\sum_j x^{(t)}_{ij}p^{(t)}_j-\beta .
--   $$
--
--   This theorem makes precise that this is a relaxation of per-round RoS.
--
--   1. **Per-round RoS implies time-average RoS.** For any instance, horizon $T\ge1$ and slack $\beta\ge0$, suppose a sequence satisfies Items 1-3 of Definition 4.1 and, in every round $t\in[T]$, every autobidder's payment $\sum_j x^{(t)}_{ij}p^{(t)}_j$ is at most its value $\sum_j x^{(t)}_{ij}v_{ij}$. Then the sequence satisfies the $\beta$-approximate time-average RoS constraints.
--
--   2. **The converse fails, even with $\beta=0$.** Take two autobidders valuing a single item at $1$ and $1/2$, with cap $M=3$ and no reserve prices. Use multipliers $(3,3)$ in round $1$ and $(1,1)$ in round $2$, and let autobidder $0$ win the item in both rounds. It pays $3/2$ in round $1$ and $1/2$ in round $2$. The average payment, $1$, equals its average value, so the exact time-average RoS constraints hold. In round $1$, however, it pays $3/2>1$, violating the per-round RoS constraint.
--
--   This is the sense in which the paper's first relaxation, which imposes the RoS constraint only on average, is a "very permissive definition" (discussion before Theorem 1.7): an autobidder may overspend in some rounds as long as it compensates in others.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), discussion before Theorem 1.7 (p. 5-6) and Definition 4.1 (pp. 18-19)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Time-average RoS is strictly weaker than per-round RoS** (Definition 4.1 and the discussion
before Theorem 1.7, arXiv:2602.09110v1, pp. 6, 18-19: "our first relaxation only imposes that the
average RoS constraint is approximately satisfied ... this very permissive definition").
1. If in every round `t ∈ [T]` every autobidder's payment is at most its value, then the sequence
   satisfies the `β`-approximate time-average RoS constraints for every `β ≥ 0`.
2. The converse fails, even for `β = 0`: two autobidders valuing one item at `1` and `1/2`, cap
   `M = 3`, two rounds with multipliers `(3, 3)` then `(1, 1)` and autobidder `0` winning both rounds,
   satisfy the exact time-average RoS constraints, yet in round `1` autobidder `0` pays `3/2 > 1`. -/
theorem time_average_ros_weaker :
    (∀ {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T : ℕ) (β : ℝ)
      (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ), 1 ≤ T → 0 ≤ β → I.IsAuctionSeq T m x →
      (∀ t ∈ Finset.Icc 1 T, ∀ i,
        ∑ j, x t i j * I.highestOther (m t) i j ≤ ∑ j, x t i j * I.val i j) →
      I.IsSecondPriceSeq T β m x) ∧
    (let I : Instance (Fin 2) (Fin 1) :=
        Instance.mk (fun i _ => ![1, 1 / 2] i) 3 (fun _ => 0) (fun _ _ => 0)
     let m : ℕ → Fin 2 → ℝ := fun t _ => if t = 1 then 3 else 1
     let x : ℕ → Fin 2 → Fin 1 → ℝ := fun _ i _ => if i = 0 then 1 else 0
     I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq 2 0 m x ∧
       ∑ j, x 1 0 j * I.val 0 j < ∑ j, x 1 0 j * I.highestOther (m 1) 0 j) := by
  sorry

end AutobidInapprox
