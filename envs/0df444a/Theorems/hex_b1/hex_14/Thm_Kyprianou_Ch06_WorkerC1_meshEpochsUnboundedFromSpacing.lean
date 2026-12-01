-- Prove2me | Theorems.hex_b1.hex_14.Thm_Kyprianou_Ch06_WorkerC1_meshEpochsUnboundedFromSpacing
-- name    : Kyprianou.Ch06.WorkerC1.meshEpochsUnboundedFromSpacing
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T22:43:05.976039+00:00
-- url     : https://prove2.me/theorems/b114e66d-48fa-5392-a44f-8b1fdd2ac244
-- title:
--   Positive mesh spacing forces unbounded epochs
-- statement:
--   If every successive epoch is at least a fixed positive distance after the previous epoch, the epoch sequence eventually exceeds every finite time.
-- source:
--   Induction gives T_j≥j d, followed by the Archimedean property.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.meshEpochsUnboundedFromSpacing
    {Omega : Type} [MeasurableSpace Omega]
    (d : NNReal)
    (T : Nat → Omega → WithTop NNReal)
    (hd : 0 < d)
    (hT0 : ∀ w, T 0 w = 0)
    (hstep : ∀ j w, T j w + (d : WithTop NNReal) ≤ T (j+1) w) :
    ∀ (w : Omega) (s : WithTop NNReal), s ≠ ⊤ → ∃ j, s < T j w := by
  sorry
