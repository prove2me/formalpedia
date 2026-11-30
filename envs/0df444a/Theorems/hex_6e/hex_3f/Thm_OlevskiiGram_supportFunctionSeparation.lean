-- Prove2me | Theorems.hex_6e.hex_3f.Thm_OlevskiiGram_supportFunctionSeparation
-- name    : OlevskiiGram.supportFunctionSeparation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:02:57.095163+00:00
-- url     : https://prove2.me/theorems/6e3f315c-041d-5158-9a38-e13cf7db8ebc
-- title:
--   Olevskii Gram: support Function Separation
-- statement:
--   Support-function separation of compact convex sets.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L841-L886
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/RealConvex.lean#L841-L886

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

theorem OlevskiiGram.supportFunctionSeparation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (K L : Set V)
    (hKcpt : IsCompact K) (hLcpt : IsCompact L)
    (_hKconv : Convex ℝ K) (hLconv : Convex ℝ L)
    (_hKnonempty : K.Nonempty) (hLnonempty : L.Nonempty)
    (hsupport :
      ∀ a : V,
        sSup ((fun x : V => inner ℝ a x) '' K) ≤
          sSup ((fun y : V => inner ℝ a y) '' L)) :
    K ⊆ L := by sorry
