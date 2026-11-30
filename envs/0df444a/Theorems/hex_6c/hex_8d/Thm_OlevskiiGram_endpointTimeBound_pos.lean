-- Prove2me | Theorems.hex_6c.hex_8d.Thm_OlevskiiGram_endpointTimeBound_pos
-- name    : OlevskiiGram.endpointTimeBound_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:19:10.921294+00:00
-- url     : https://prove2.me/theorems/6c8d3414-f269-53e4-93de-18732b2b8c07
-- title:
--   Olevskii Gram: endpoint Time Bound pos
-- statement:
--   For a strictly inactive scalar constraint with nonzero derivative, the endpoint
--   time is positive.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L527-L539
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L527-L539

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

theorem OlevskiiGram.endpointTimeBound_pos {u v : ℝ}
    (hu : |u| < 1) (hv : v ≠ 0) :
    0 < endpointTimeBound u v := by sorry
