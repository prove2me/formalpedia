-- Prove2me | Theorems.hex_ae.hex_9f.Thm_FluidGreedyMatching_CliqueBomb_fl_end_phase
-- name    : FluidGreedyMatching.CliqueBomb.fl_end_phase
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:01:25.898818+00:00
-- url     : https://prove2.me/theorems/ae9f43ca-f694-5198-a3f7-bdb5dc9e8c19
-- title:
--   End phase of MRG on a Double-Bomb: termination and remaining matching edges
-- statement:
--   Let $G=G_n^{\kappa}(\sigma)$ be a Double-Bomb graph and run MRG from an arbitrary state $(U,M)$.
--
--   1. (Termination) After $s$ further steps the active set is either empty or has at most $|U|-s$ vertices.
--   2. (Remaining edges) Suppose every selected edge of $M$ has both endpoints inactive. If after some number of steps the active set is empty and the selected set is $M'$, then
--   $$\big|\,|M'|-|M|-N_{11}(U)\,\big|\le H_X(U)+H_Y(U),$$
--   where $N_{11}(U)$ is the number of satellite pairs $p_jq_j$ with both endpoints in $U$ and $H_X(U),H_Y(U)$ are the numbers of active hubs.
--
--   Every edge of the graph between active vertices contains a hub or is a satellite pair edge; every intact pair is eventually covered by a new edge; and the new edges form a matching. Hence, once few hubs remain, the rest of the run adds the intact satellite pairs up to an error bounded by the number of remaining hubs. This is the end-phase estimate (C4) with $\Phi=n_{11}$.
-- source:
--   Mukherjee, Fluid Limits and Upper Bounds for Randomized Greedy Matching, STOC 2027 #492, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/492.pdf, Lemma 5.1 (C4), p. 24, and the proof of Theorem 1.2

import Mathlib
import Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

namespace FluidGreedyMatching.CliqueBomb

theorem fl_end_phase (σ : ℝ) (κ : Bool) (n : ℕ) :
    (∀ (S S' : RunState (BombVertex n (satellites σ n))) (s : ℕ),
      iterLaw (stepLaw (doubleBomb σ κ n) none) S s S' ≠ 0 →
      S'.1 = ∅ ∨ S'.1.card + s ≤ S.1.card) ∧
    (∀ (S S' : RunState (BombVertex n (satellites σ n))) (s : ℕ),
      (∀ e ∈ S.2, ∀ v ∈ e, v ∉ S.1) →
      iterLaw (stepLaw (doubleBomb σ κ n) none) S s S' ≠ 0 → S'.1 = ∅ →
      |(S'.2.card : ℝ) - S.2.card - pairCount S.1 true true| ≤
        (hubClassCount S.1 0 : ℝ) + hubClassCount S.1 1) := by sorry

end FluidGreedyMatching.CliqueBomb
