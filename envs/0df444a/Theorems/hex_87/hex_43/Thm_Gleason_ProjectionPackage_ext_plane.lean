-- Prove2me | Theorems.hex_87.hex_43.Thm_Gleason_ProjectionPackage_ext_plane
-- name    : Gleason.ProjectionPackage.ext_plane
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:58:23.538806+00:00
-- url     : https://prove2.me/theorems/87431f2b-bc18-4b62-be55-6c0e2eacf4f7
-- title:
--   Projection Package: ext plane
-- statement:
--   **The extension on a complex plane is a Hermitian form:** for an orthonormal pair `(x, y)`
--   and all `a b : ℂ`, `ext (a x + b y) = f x |a|² + f y |b|² + 2 Re (conj a · b · S)`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L402-L437
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L402-L437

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

theorem Gleason.ProjectionPackage.ext_plane (hreg : IsRealPlaneRegular OP.frame) {x y : EuclideanSpace ℂ (Fin N)}
    (hxy : Orthonormal ℂ ![x, y]) (a b : ℂ) :
    OP.ext (a • x + b • y)
      = OP.frame x * ‖a‖ ^ 2 + OP.frame y * ‖b‖ ^ 2 + 2 * (conj a * b * OP.planeCoeff x y).re := by sorry
