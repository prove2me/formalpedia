-- Prove2me | Theorems.hex_6d.hex_88.Thm_Gleason_ProjectionPackage_norm_inv_smul_self
-- name    : Gleason.ProjectionPackage.norm_inv_smul_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:58:20.936262+00:00
-- url     : https://prove2.me/theorems/6d8815f6-c28a-4d8c-abc1-ba62f58130e1
-- title:
--   Projection Package: norm inv smul self
-- statement:
--   The normalisation of a nonzero vector is a unit vector.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L351-L355
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L351-L355

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)

theorem Gleason.ProjectionPackage.norm_inv_smul_self {v : EuclideanSpace ℂ (Fin N)} (hv : v ≠ 0) :
    ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := by sorry
