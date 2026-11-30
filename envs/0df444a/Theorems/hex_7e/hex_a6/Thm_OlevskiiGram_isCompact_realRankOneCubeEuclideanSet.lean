-- Prove2me | Theorems.hex_7e.hex_a6.Thm_OlevskiiGram_isCompact_realRankOneCubeEuclideanSet
-- name    : OlevskiiGram.isCompact_realRankOneCubeEuclideanSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:27:17.893169+00:00
-- url     : https://prove2.me/theorems/7ea6031e-88d6-5c49-b958-68393907d995
-- title:
--   Olevskii Gram: is Compact real Rank One Cube Euclidean Set
-- statement:
--   The flattened rank-one cube image is compact.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L979-L994
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L979-L994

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

theorem OlevskiiGram.isCompact_realRankOneCubeEuclideanSet
    {d : Type*} [Fintype d] :
    IsCompact (realRankOneCubeEuclideanSet d) := by sorry
