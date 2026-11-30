-- Prove2me | Theorems.hex_72.hex_71.Thm_OlevskiiGram_convexHull_eq_finiteBarycentricHull
-- name    : OlevskiiGram.convexHull_eq_finiteBarycentricHull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:27:53.893717+00:00
-- url     : https://prove2.me/theorems/72713ff2-159d-55f7-a9e9-0294f02f2f1c
-- title:
--   Olevskii Gram: convex Hull eq finite Barycentric Hull
-- statement:
--   In finite dimension, the convex hull is the Caratheodory-sized barycentric union.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1077-L1099
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1077-L1099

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

theorem OlevskiiGram.convexHull_eq_finiteBarycentricHull
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (s : Set E) :
    convexHull ℝ s = finiteBarycentricHull s := by sorry
