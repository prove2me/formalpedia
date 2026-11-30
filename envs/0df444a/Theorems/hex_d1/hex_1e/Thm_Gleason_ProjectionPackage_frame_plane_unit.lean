-- Prove2me | Theorems.hex_d1.hex_1e.Thm_Gleason_ProjectionPackage_frame_plane_unit
-- name    : Gleason.ProjectionPackage.frame_plane_unit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:55:49.428415+00:00
-- url     : https://prove2.me/theorems/d11e901e-656e-5aa5-89a8-c6ed78cc0d9c
-- title:
--   Projection Package: frame plane unit
-- statement:
--   **The frame function on the unit circle of a complex plane:** for `|a|² + |b|² = 1`,
--   `f (a x + b y) = f x |a|² + f y |b|² + 2 Re (conj a · b · S)`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L288-L336
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L288-L336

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

theorem Gleason.ProjectionPackage.frame_plane_unit (hreg : IsRealPlaneRegular OP.frame) {x y : EuclideanSpace ℂ (Fin N)}
    (hxy : Orthonormal ℂ ![x, y]) {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    OP.frame (a • x + b • y)
      = OP.frame x * ‖a‖ ^ 2 + OP.frame y * ‖b‖ ^ 2 + 2 * (conj a * b * OP.planeCoeff x y).re := by sorry
