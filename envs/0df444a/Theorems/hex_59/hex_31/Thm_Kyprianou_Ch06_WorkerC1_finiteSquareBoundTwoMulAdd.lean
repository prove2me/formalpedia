-- Prove2me | Theorems.hex_59.hex_31.Thm_Kyprianou_Ch06_WorkerC1_finiteSquareBoundTwoMulAdd
-- name    : Kyprianou.Ch06.WorkerC1.finiteSquareBoundTwoMulAdd
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T23:58:12.94552+00:00
-- url     : https://prove2.me/theorems/593199d4-89fb-58d3-a6bc-9c84ac785c02
-- title:
--   Finite (2i+1) square bound for unit-bounded nonnegative sequences
-- statement:
--   For a nonnegative sequence bounded by one, the square of a finite partial sum is bounded by the weighted sum with weights 2i+1. Finite core of the renewal second-moment estimate for normalised maximum-contact meshes.
-- source:
--   Extracted have hFinIneq from work_fix30.lean proof of Kyprianou.Ch06.WorkerC1.normalisedContactMeshDiscountedPotentialEstimates; needed to bound E[(sum D)^2] before renewal expectations.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic

theorem Kyprianou.Ch06.WorkerC1.finiteSquareBoundTwoMulAdd (x : Nat → Real) (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) : ∀ N, ((∑ i ∈ Finset.range N, x i)^2 ≤ ∑ i ∈ Finset.range N, ((2*(i:Real)+1) * x i)) := by sorry
