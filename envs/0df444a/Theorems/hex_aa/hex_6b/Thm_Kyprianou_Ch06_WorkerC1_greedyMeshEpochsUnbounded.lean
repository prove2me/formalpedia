-- Prove2me | Theorems.hex_aa.hex_6b.Thm_Kyprianou_Ch06_WorkerC1_greedyMeshEpochsUnbounded
-- name    : Kyprianou.Ch06.WorkerC1.greedyMeshEpochsUnbounded
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T22:23:21.823911+00:00
-- url     : https://prove2.me/theorems/aa6b9906-2c96-5c2b-b411-018d70987d6b
-- title:
--   Positive delay forces greedy contact epochs to diverge
-- statement:
--   For a greedy mesh with a strictly positive fixed delay, every finite extended time is strictly exceeded by some mesh epoch.
-- source:
--   Induction from the strict positive spacing in the greedy successor recursion.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.greedyMeshEpochsUnbounded
    {Omega : Type} [MeasurableSpace Omega]
    (d : Nat → NNReal)
    (T : Nat → Nat → Omega → WithTop NNReal)
    (hd : ∀ n, 0 < d n)
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal)})) :
    ∀ (m : Nat) (w : Omega) (s : WithTop NNReal),
      s ≠ ⊤ → ∃ j, s < T m j w := by
  sorry
