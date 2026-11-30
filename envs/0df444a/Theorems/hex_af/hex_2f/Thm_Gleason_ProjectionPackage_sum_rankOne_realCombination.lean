-- Prove2me | Theorems.hex_af.hex_2f.Thm_Gleason_ProjectionPackage_sum_rankOne_realCombination
-- name    : Gleason.ProjectionPackage.sum_rankOne_realCombination
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:32:31.215009+00:00
-- url     : https://prove2.me/theorems/af2ffe6f-d84e-4ca3-b249-4e0b1d9fdeb3
-- title:
--   Projection Package: sum rank One real Combination
-- statement:
--   The rank-one projections of a transported orthonormal basis sum to those of `e`:
--   `∑ⱼ |wⱼ⟩⟨wⱼ| = E (B Bᴴ) Eᴴ = E Eᴴ = ∑ᵢ |eᵢ⟩⟨eᵢ|`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L309-L333
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L309-L333

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)

theorem Gleason.ProjectionPackage.sum_rankOne_realCombination {k : ℕ} (e : Fin k → EuclideanSpace ℂ (Fin N))
    (b : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k))) :
    ∑ j, rankOne (realCombination e (b j)) = ∑ i, rankOne (e i) := by sorry
