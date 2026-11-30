-- Prove2me | Theorems.hex_7e.hex_7c.Thm_FluidGreedyMatching_CliqueBomb_fl_step_support
-- name    : FluidGreedyMatching.CliqueBomb.fl_step_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:01:32.293336+00:00
-- url     : https://prove2.me/theorems/7e7cf2c4-04c9-4e99-9cd4-3ba1b8004cd3
-- title:
--   One MRG step on a Double-Bomb preserves the invariant and moves counters by at most 2
-- statement:
--   Let $G=G_n^{\kappa}(\sigma)$ be the Double-Bomb graph with hub classes $X,Y$, antenna classes $X',Y'$ of size $n$ and satellite classes $P,Q$ of size $m=\lfloor\sigma n\rfloor$. A state of MRG is a pair $(U,M)$ of the active vertex set and the selected edge set. Call a state *regular* if every active hub has its antenna active, every selected edge has both endpoints inactive, and $2|M|+|U|\le 4n+2m$.
--
--   1. The initial state $(V(G),\emptyset)$ is regular.
--   2. If $(U,M)$ is regular and $(U',M')$ has positive probability after one MRG step, then $(U',M')$ is regular, and each of the eight counters
--   $$(H_X,H_Y,W_X,W_Y,N_{11},N_{10},N_{01},|M|)$$
--   (active hubs, active antennas, intact satellite pairs, pairs with only the $P$- or only the $Q$-satellite active, matching size) changes by at most $2$ in absolute value.
--
--   These are the bounded-jump part of condition (C1) and the structural facts used for the drift computation.
-- source:
--   Mukherjee, Fluid Limits and Upper Bounds for Randomized Greedy Matching, STOC 2027 #492, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/492.pdf, Lemma 5.1 (C1), p. 23, and Table 3

import Mathlib
import Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

namespace FluidGreedyMatching.CliqueBomb

theorem fl_step_support (σ : ℝ) (κ : Bool) (n : ℕ) :
    BombInv ((Finset.univ, ∅) : RunState (BombVertex n (satellites σ n))) ∧
    ∀ S S' : RunState (BombVertex n (satellites σ n)), BombInv S →
      stepLaw (doubleBomb σ κ n) none S S' ≠ 0 →
      BombInv S' ∧ ∀ i, |bombCounts S' i - bombCounts S i| ≤ 2 := by sorry

end FluidGreedyMatching.CliqueBomb
