-- Prove2me | Theorems.hex_d5.hex_78.Thm_Gleason_ProjectionPackage_gleason_representation_of_core
-- name    : Gleason.ProjectionPackage.gleason_representation_of_core
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:05:20.31196+00:00
-- url     : https://prove2.me/theorems/d578ec06-8726-4a70-b06a-a92afb40a7bb
-- title:
--   Projection Package: gleason representation of core
-- statement:
--   ★★ **Gleason's theorem for `ℂᴺ`, `N ≥ 3`, from the core lemma.** For every projection
--   package `OP` there is a unique density matrix `ρ` with `OP.p P = Re Tr(ρ P)` for every orthogonal
--   projection `P`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Reduction.lean#L63-L72
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Reduction.lean#L63-L72

module
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
public import Definitions.hex_2b.hex_e6.Def_GleasonFinite_Gleason_Reduction
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexOrder
open Gleason
variable {N : ℕ}

theorem Gleason.ProjectionPackage.gleason_representation_of_core (hcore : CoreLemma) (hN : 3 ≤ N)
    (OP : ProjectionPackage N) :
    ∃! ρ : Matrix (Fin N) (Fin N) ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      ∀ P, IsStarProjection P → OP.p P = ((ρ * P).trace).re := by sorry
