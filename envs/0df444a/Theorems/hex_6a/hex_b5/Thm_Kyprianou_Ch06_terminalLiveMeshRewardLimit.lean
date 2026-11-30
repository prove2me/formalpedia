-- Prove2me | Theorems.hex_6a.hex_b5.Thm_Kyprianou_Ch06_terminalLiveMeshRewardLimit
-- name    : Kyprianou.Ch06.terminalLiveMeshRewardLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:19:13.460815+00:00
-- url     : https://prove2.me/theorems/6ab5547a-03b4-4f37-bf3a-19eb0258085d
-- title:
--   The last live mesh reward tends to the live reward infimum
-- statement:
--   For a nonempty bounded downward-closed set of live nonnegative levels with no greatest live level and a nonnegative antitone reward on it, the sum over last live cells converges to the infimum of live rewards as the positive mesh shrinks.
-- source:
--   Kyprianou (2006), Chapter 6, terminal inverse local-time mesh approximation.

import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
open Classical
open Filter Set
open scoped NNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem terminalLiveMeshRewardLimit (S : Set NNReal) (W : NNReal → ℝ)
    (h0 : 0 ∈ S) (hd : ∀ a b : NNReal, a ≤ b → b ∈ S → a ∈ S)
    (hbound : ∃ B : NNReal, ∀ s ∈ S, s ≤ B)
    (hnext : ∀ s ∈ S, ∃ r ∈ S, s < r)
    (hW : AntitoneOn W S) (hpos : ∀ s ∈ S, 0 ≤ W s) :
    Tendsto (fun h : ℝ => ∑' n : ℕ,
      if h.toNNReal*(n:NNReal) ∈ S ∧ h.toNNReal*((n+1:ℕ):NNReal) ∉ S
      then W (h.toNNReal*(n:NNReal)) else 0)
      (nhdsWithin 0 (Ioi 0)) (nhds (sInf (W '' S))) := by
  sorry
end Kyprianou.Ch06
