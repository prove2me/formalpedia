-- Prove2me | Theorems.hex_52.hex_c5.Thm_OlevskiiGram_posPart_eq_cfc_posPart
-- name    : OlevskiiGram.posPart_eq_cfc_posPart
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:44:25.846242+00:00
-- url     : https://prove2.me/theorems/52c5d685-da3c-57fd-9d19-57fe6acdfb2f
-- title:
--   Olevskii Gram: pos Part eq cfc pos Part
-- statement:
--   Mathlib's CFC positive part agrees with the explicit Hermitian matrix `cfc`.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1323-L1329
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L1323-L1329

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

theorem OlevskiiGram.posPart_eq_cfc_posPart
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.IsHermitian) :
    A⁺ = hA.cfc (fun x : ℝ => x⁺) := by sorry
