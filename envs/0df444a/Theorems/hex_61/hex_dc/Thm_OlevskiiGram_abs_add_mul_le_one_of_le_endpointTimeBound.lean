-- Prove2me | Theorems.hex_61.hex_dc.Thm_OlevskiiGram_abs_add_mul_le_one_of_le_endpointTimeBound
-- name    : OlevskiiGram.abs_add_mul_le_one_of_le_endpointTimeBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:19:17.639131+00:00
-- url     : https://prove2.me/theorems/61dcc1d8-50bd-58c6-88f2-bd2cc3183418
-- title:
--   Olevskii Gram: abs add mul le one of le endpoint Time Bound
-- statement:
--   If `0 ≤ t` is below the scalar endpoint time, then the corresponding scalar
--   constraint remains feasible.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L545-L576
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L545-L576

import Definitions.hex_a5.hex_c1.Def_Lean_Code_Definitions
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram

theorem OlevskiiGram.abs_add_mul_le_one_of_le_endpointTimeBound {u v t : ℝ}
    (hu : |u| ≤ 1) (htnonneg : 0 ≤ t)
    (htle : t ≤ endpointTimeBound u v) :
    |u + t * v| ≤ 1 := by sorry
