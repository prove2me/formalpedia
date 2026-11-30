-- Prove2me | Theorems.hex_a3.hex_88.Thm_Kyprianou_Ch06_WorkerC1_greedyMeshTranslatedCountLimit
-- name    : Kyprianou.Ch06.WorkerC1.greedyMeshTranslatedCountLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:04:02.656221+00:00
-- url     : https://prove2.me/theorems/a388162c-2022-5c3d-b216-c0ad32a89a7c
-- title:
--   Translated greedy mesh counts converge to the original clock increment
-- statement:
--   For translated contact sets and strict delayed greedy meshes, whenever the normalised original counts converge pointwise and their normalisation tends to zero, the normalised restarted counts converge to the corresponding increment of the original limit.
-- source:
--   Kyprianou (2006), Theorem 6.7, regenerative clock construction.

import Theorems.hex_69.hex_fd.Thm_Kyprianou_Ch06_WorkerC1_strictContactSuccessorTranslation
import Theorems.hex_55.hex_2b.Thm_Kyprianou_Ch06_WorkerC1_delayedEpochPrefixCount
import Theorems.hex_d5.hex_81.Thm_Kyprianou_Ch06_WorkerC1_greedyRestartCountError
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.greedyMeshTranslatedCountLimit
    (C D : Set NNReal) (s : NNReal)
    (hD : ∀ t : NNReal, t ∈ D ↔ s+t ∈ C)
    (d c : Nat → NNReal) (hd : ∀ n, 0 < d n)
    (hc : Tendsto c atTop (nhds 0))
    (x y : Nat → Nat → WithTop NNReal)
    (hx0 : ∀ n, x n 0 = 0) (hy0 : ∀ n, y n 0 = 0)
    (hx : ∀ n i, x n (i+1) = sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
      {r | x n i + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧ r ∈ C}))
    (hy : ∀ n i, y n (i+1) = sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
      {r | y n i + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧ r ∈ D}))
    (L : NNReal → NNReal)
    (hL : ∀ t : NNReal, Tendsto (fun n => c n * ({i : Nat | x n i ≤ (t : WithTop NNReal)}.ncard : NNReal))
      atTop (nhds (L t))) :
    ∀ t : NNReal, Tendsto (fun n => c n * ({i : Nat | y n i ≤ (t : WithTop NNReal)}.ncard : NNReal))
      atTop (nhds (L (s+t)-L s)) := by
  sorry
