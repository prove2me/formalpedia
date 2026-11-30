-- Prove2me | Theorems.hex_a6.hex_56.Thm_OlevskiiGram_trace_mul_realConvexCombination
-- name    : OlevskiiGram.trace_mul_realConvexCombination
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:51:52.600727+00:00
-- url     : https://prove2.me/theorems/a6560f2e-f37f-5724-9368-3ba26a2c51f9
-- title:
--   Olevskii Gram: trace mul real Convex Combination
-- statement:
--   Trace pairing with a finite convex combination of rank-one matrices.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1429-L1449
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1429-L1449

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

theorem OlevskiiGram.trace_mul_realConvexCombination
    {n : Type*} [Fintype n]
    {m : ℕ} (A G : Matrix n n ℝ) (p : Fin m → ℝ) (q : Fin m → n → ℝ)
    (hentry : ∀ a b, G a b = ∑ r, p r * q r a * q r b) :
    (A * G).trace = ∑ r, p r * realQuadraticForm A (q r) := by sorry
