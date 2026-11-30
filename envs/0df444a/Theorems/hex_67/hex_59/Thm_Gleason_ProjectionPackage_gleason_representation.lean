-- Prove2me | Theorems.hex_67.hex_59.Thm_Gleason_ProjectionPackage_gleason_representation
-- name    : Gleason.ProjectionPackage.gleason_representation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:33:49.161061+00:00
-- url     : https://prove2.me/theorems/6759d959-da68-4196-9355-ccbf81d3d3fe
-- title:
--   Projection Package: gleason representation
-- statement:
--   ★★ **Gleason's theorem for `ℂᴺ`, `N ≥ 3`.** For every projection package `OP` there is a
--   unique density matrix `ρ` with `OP.p P = Re Tr(ρ P)` for every orthogonal projection `P`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Core.lean#L56-L59
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Core.lean#L56-L59

module
public import Definitions.hex_2b.hex_e6.Def_GleasonFinite_Gleason_Reduction
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Definitions.hex_27.hex_c1.Def_GleasonFinite_Gleason_Core
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexOrder
open Gleason
variable {N : ℕ}

theorem Gleason.ProjectionPackage.gleason_representation (OP : ProjectionPackage N) (hN : 3 ≤ N) :
    ∃! ρ : Matrix (Fin N) (Fin N) ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      ∀ P, IsStarProjection P → OP.p P = ((ρ * P).trace).re := by sorry
