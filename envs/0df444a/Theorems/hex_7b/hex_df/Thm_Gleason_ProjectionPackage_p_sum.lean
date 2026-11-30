-- Prove2me | Theorems.hex_7b.hex_df.Thm_Gleason_ProjectionPackage_p_sum
-- name    : Gleason.ProjectionPackage.p_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:41:37.186992+00:00
-- url     : https://prove2.me/theorems/7bdf3b00-fef8-4168-b797-ad75d1ee0399
-- title:
--   Projection Package: p sum
-- statement:
--   **Additivity over any finite family of pairwise-orthogonal projections.**
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L227-L237
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L227-L237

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

theorem Gleason.ProjectionPackage.p_sum {ι : Type*} (P : ι → Matrix (Fin N) (Fin N) ℂ)
    (hP : ∀ i, IsStarProjection (P i)) (horth : ∀ i j, i ≠ j → P i * P j = 0) (s : Finset ι) :
    OP.p (∑ i ∈ s, P i) = ∑ i ∈ s, OP.p (P i) := by sorry
