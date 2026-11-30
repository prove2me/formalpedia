-- Prove2me | Theorems.hex_67.hex_05.Thm_PvsNP_dimension_le_sum_of_complete_readouts
-- name    : PvsNP.dimension_le_sum_of_complete_readouts
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T20:26:28.031801+00:00
-- url     : https://prove2.me/theorems/6705deab-33d9-460e-9c32-85508a925e6a
-- title:
--   The dimensions of complete linear readouts bound the source dimension
-- statement:
--   Suppose finitely many linear maps from a finite-dimensional source jointly detect every nonzero vector. Then the source dimension is at most the sum of the dimensions of the maps’ images.
-- source:
--   The rank charge on an affine digest fibre for any realised partition of its input coordinates.

import Mathlib

theorem PvsNP.dimension_le_sum_of_complete_readouts {F V Key : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype Key]
    {W : Key → Type*} [∀ k, AddCommGroup (W k)] [∀ k, Module F (W k)]
    (readout : ∀ k, V →ₗ[F] W k)
    (complete : ∀ v, (∀ k, readout k v = 0) → v = 0) :
    Module.finrank F V ≤ ∑ k, Module.finrank F ((readout k).range) := by sorry
