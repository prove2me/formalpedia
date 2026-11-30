-- Prove2me | Theorems.hex_b6.hex_e0.Thm_Gleason_ProjectionPackage_ext_parallelogram_plane
-- name    : Gleason.ProjectionPackage.ext_parallelogram_plane
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:58:32.363624+00:00
-- url     : https://prove2.me/theorems/b6e092bb-cd42-40e1-919b-4a0fa924b787
-- title:
--   Projection Package: ext parallelogram plane
-- statement:
--   The parallelogram law on a complex plane.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L440-L446
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L440-L446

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

theorem Gleason.ProjectionPackage.ext_parallelogram_plane (hreg : IsRealPlaneRegular OP.frame)
    {x y : EuclideanSpace ℂ (Fin N)} (hxy : Orthonormal ℂ ![x, y]) (a b a' b' : ℂ) :
    OP.ext ((a + a') • x + (b + b') • y) + OP.ext ((a - a') • x + (b - b') • y)
      = 2 * OP.ext (a • x + b • y) + 2 * OP.ext (a' • x + b' • y) := by sorry
