-- Prove2me | Theorems.hex_99.hex_4c.Thm_NullConeGravity_filling_gram_rank_and_null_space
-- name    : NullConeGravity.filling_gram_rank_and_null_space
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T22:39:39.12027+00:00
-- url     : https://prove2.me/theorems/994c3c7b-547d-4b2a-ae70-a9945dae9295
-- title:
--   Filling Gram rank and null superpositions in Chandrasekaran Eq. (5.70)
-- statement:
--   For finitely many preparations in one finite-dimensional complex Hilbert space, the Gram quadratic form gives the squared norm of the superposition. The Gram rank is at most the ambient dimension, its kernel consists of the null superpositions, and an overcomplete family has a nonzero coefficient vector in that kernel.
-- source:
--   https://arxiv.org/html/2611.34924v1#S5.E70

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank

open Matrix

theorem NullConeGravity.filling_gram_rank_and_null_space {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (v : ι → H) :
    let G := Matrix.gram ℂ v
    (∀ c : ι → ℂ, (star c ⬝ᵥ (G *ᵥ c)).re = ‖∑ i, c i • v i‖ ^ 2) ∧
      G.rank ≤ Module.finrank ℂ H ∧
      (∀ c : ι → ℂ, G *ᵥ c = 0 ↔ (∑ i, c i • v i) = 0) ∧
      (Module.finrank ℂ H < Fintype.card ι → ∃ c : ι → ℂ, c ≠ 0 ∧ G *ᵥ c = 0) := by
  sorry
