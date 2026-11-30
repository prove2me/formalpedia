-- Prove2me | Theorems.hex_c1.hex_45.Thm_Gleason_ProjectionPackage_crossTerm_phase
-- name    : Gleason.ProjectionPackage.crossTerm_phase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:53:51.92616+00:00
-- url     : https://prove2.me/theorems/c14592b8-6ce0-4959-b1b7-f1f9cc80d628
-- title:
--   Projection Package: cross Term phase
-- statement:
--   **The cross term is a first-degree trigonometric polynomial in the phase:** for a unit `e`,
--   `crossTerm f x (e • y) = β₁ Re e + β₂ Im e` with `β₁ = (f w − f w')/2`,
--   `β₂ = − crossTerm f w w'` for the equator pair `(w, w')`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L242-L275
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L242-L275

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

theorem Gleason.ProjectionPackage.crossTerm_phase (hreg : IsRealPlaneRegular OP.frame) {x y : EuclideanSpace ℂ (Fin N)}
    (hxy : Orthonormal ℂ ![x, y]) {e : ℂ} (he : ‖e‖ = 1) :
    crossTerm OP.frame x (e • y)
      = (OP.frame (invSqrtTwo • (x + y))
          - OP.frame (invSqrtTwo • (Complex.I • (x - y)))) / 2 * e.re
        - crossTerm OP.frame (invSqrtTwo • (x + y))
          (invSqrtTwo • (Complex.I • (x - y))) * e.im := by sorry
