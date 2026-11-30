-- Prove2me | Theorems.hex_5a.hex_44.Thm_inner_blockSum
-- name    : inner_blockSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:54.018518+00:00
-- url     : https://prove2.me/theorems/5a446647-be6d-5938-83e6-a6362c508c4c
-- title:
--   inner block Sum: inner block Sum
-- statement:
--   Coordinates of the block part of a vector.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4246-L4251
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4246-L4251

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ}
omit [FiniteDimensional ℂ F]

theorem inner_blockSum {ι : Type*} [Fintype ι] [DecidableEq ι] (u : OrthonormalBasis ι ℂ F)
    (Z : Finset ι) (x : F) (j : ι) :
    ⟪u j, ∑ i ∈ Z, ⟪u i, x⟫_ℂ • u i⟫_ℂ = if j ∈ Z then ⟪u j, x⟫_ℂ else 0 := by sorry
