-- Prove2me | Theorems.hex_b3.hex_42.Thm_Gleason_rankOne_smul_of_norm_one
-- name    : Gleason.rankOne_smul_of_norm_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:39:59.943147+00:00
-- url     : https://prove2.me/theorems/b3424361-c75c-4518-9689-a061367784f4
-- title:
--   Gleason: rank One smul of norm one
-- statement:
--   Phase invariance: `|c v⟩⟨c v| = |v⟩⟨v|` for `‖c‖ = 1`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L149-L156
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L149-L156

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

theorem Gleason.rankOne_smul_of_norm_one {c : ℂ} (hc : ‖c‖ = 1) (v : EuclideanSpace ℂ (Fin N)) :
    rankOne (c • v) = rankOne v := by sorry
