-- Prove2me | Theorems.hex_ab.hex_6d.Thm_Kyprianou_Ch06_WorkerC1_delayedMeshPairPathwiseBounds
-- name    : Kyprianou.Ch06.WorkerC1.delayedMeshPairPathwiseBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:36:43.484905+00:00
-- url     : https://prove2.me/theorems/ab6d558c-49ec-5948-9283-36305d6f6876
-- title:
--   Pathwise right constancy and inverse discount bound for delayed mesh pairs
-- statement:
--   For two positive-spacing delayed meshes, both discounted cumulative sums are locally constant to the right of every time. A uniform bound on their discounted difference up to a horizon gives a uniform bound on the unweighted normalised count difference up to that horizon, with multiplier twice the exponential of the horizon.
-- source:
--   Finite atomic mesh and Abel summation.

import Theorems.hex_42.hex_34.Thm_Kyprianou_Ch06_WorkerC1_delayedMeshFiniteAtomicRepresentation
import Theorems.hex_28.hex_5c.Thm_Kyprianou_Ch06_WorkerC1_finiteMeshUndiscountDifference
import Mathlib
open Set Filter
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.delayedMeshPairPathwiseBounds
    (x y : Nat → WithTop NNReal) (d f : NNReal) (hd : 0 < d) (hf : 0 < f)
    (hx : ∀ i, x i + (d : WithTop NNReal) ≤ x (i+1))
    (hy : ∀ i, y i + (f : WithTop NNReal) ≤ y (i+1))
    (c a : NNReal) :
    let D (z : Nat → WithTop NNReal) (i : Nat) : Real :=
      if z i = ⊤ then 0 else Real.exp (-(((z i).untopD 0 : NNReal) : Real))
    let Z (z : Nat → WithTop NNReal) (q t : NNReal) : Real :=
      (q : Real) * ∑' i, if z i ≤ (t : WithTop NNReal) then D z i else 0
    (∀ t : NNReal, ∃ u > t, ∀ v ∈ Icc t u, Z x c v = Z x c t ∧ Z y a v = Z y a t) ∧
    (∀ b : NNReal, ∀ e : Real, 0 ≤ e →
      (∀ t : NNReal, t ≤ b → |Z x c t - Z y a t| ≤ e) →
      ∀ t : NNReal, t ≤ b →
        dist (c * ({i : Nat | x i ≤ (t : WithTop NNReal)}.ncard : NNReal))
          (a * ({i : Nat | y i ≤ (t : WithTop NNReal)}.ncard : NNReal)) ≤
          2 * Real.exp (b : Real) * e) := by
  sorry
