-- Prove2me | Theorems.hex_d6.hex_d0.Thm_OlevskiiGram_mem_barycentricImageSet_of_finset_convexHull
-- name    : OlevskiiGram.mem_barycentricImageSet_of_finset_convexHull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:28:25.395774+00:00
-- url     : https://prove2.me/theorems/d6d05f42-2db3-4a63-9288-3026d2a614d8
-- title:
--   Olevskii Gram: mem barycentric Image Set of finset convex Hull
-- statement:
--   Membership in the convex hull of a finite subset gives an explicit barycentric
--   image point.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1045-L1074
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1045-L1074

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

theorem OlevskiiGram.mem_barycentricImageSet_of_finset_convexHull
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {t : Finset E} {x : E}
    (hts : (t : Set E) ⊆ s) (hx : x ∈ convexHull ℝ (t : Set E)) :
    x ∈ barycentricImageSet s (Fintype.card t) := by sorry
