-- Prove2me | Theorems.hex_7e.hex_df.Thm_MIPRE_Introspection_AuxiliaryCanonical_canonicalProg_correct
-- name    : MIPRE.Introspection.AuxiliaryCanonical.canonicalProg_correct
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-17T02:49:05.613501+00:00
-- url     : https://prove2.me/theorems/7edfcd5d-5193-4b20-a957-6b7bfe27b863
-- title:
--   Lemma canonicalProg_correct of the MIP* = RE formalization
-- statement:
--   A statement of the module `MIPRE.Foundations.Introspection.AuxiliaryCanonicalProgram` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). Verified canonical binary elimination for auxiliary dual checks. The effective elimination library chooses the first nonzero coordinate at each insertion. Its resulting pivot set is exactly the dimension-defined canonical pivot set used by `CL.canonLin`. Thus its residual, not merely an arbitrary equivalent quotient representative, computes that canonical map.
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.Introspection
--   open MIPRE.Introspection.AuxiliaryCanonical
--   open MIPRE.Cost MIPRE.Cost.PolyTimeFun MIPRE.LowDegree.BinaryLinear
--   open Finset Submodule Module
--   variable {n t : ℕ}
--
--   theorem MIPRE.Introspection.AuxiliaryCanonical.canonicalProg_correct (vs : List (Fin n → ZMod 2)) (v : Fin n → ZMod 2) :
--       canonicalProg (vs.map vectorBits,vectorBits v) =
--         vectorBits (CL.canonLin (Submodule.span (ZMod 2) {x | x ∈ vs}) v)
--   ```
--
--   **Formalization Note** `MIPRE.Introspection.AuxiliaryCanonical.canonicalProg_correct` is declared in `MIPRE/Foundations/Introspection/AuxiliaryCanonicalProgram.lean`, lines 171–188. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Introspection/AuxiliaryCanonicalProgram.lean#L171-L188; blueprint lem:intro-executable-padded-auxiliary

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.List.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_92.hex_c1.Def_MIPRE_Foundations_CL_Canonical
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
import Definitions.hex_91.hex_32.Def_MIPRE_Foundations_LowDegree_BinaryRepresentation
import Definitions.hex_c4.hex_67.Def_MIPRE_Foundations_LowDegree_BinaryPolynomial
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib
import Definitions.hex_bd.hex_d3.Def_MIPRE_Foundations_SAT_Flatten
import Definitions.hex_a4.hex_e6.Def_MIPRE_Foundations_Cost_Reader
import Definitions.hex_9f.hex_d1.Def_MIPRE_Foundations_SAT_FmlProg
import Definitions.hex_19.hex_30.Def_MIPRE_Foundations_SAT_ArrayProg
import Definitions.hex_f0.hex_4f.Def_MIPRE_Foundations_LowDegree_BinaryLinear
import Definitions.hex_e9.hex_28.Def_MIPRE_Foundations_LowDegree_BinaryElimination
import Definitions.hex_da.hex_b5.Def_MIPRE_Foundations_LowDegree_BinaryBasisProg
import Definitions.hex_45.hex_77.Def_MIPRE_Foundations_LowDegree_BinaryEchelon
import Definitions.hex_44.hex_c2.Def_MIPRE_Foundations_LowDegree_BinaryEchelon_B
import Definitions.hex_f3.hex_94.Def_MIPRE_Foundations_LowDegree_BinaryBasis
import Definitions.hex_eb.hex_d0.Def_MIPRE_Foundations_LowDegree_BinarySolve
import Definitions.hex_c6.hex_ba.Def_MIPRE_Foundations_LowDegree_BinarySolve_B
import Definitions.hex_87.hex_38.Def_MIPRE_Foundations_LowDegree_BinaryMatrixSolve
import Definitions.hex_d3.hex_19.Def_MIPRE_Foundations_LowDegree_BinaryMatrixSolve_B
import Definitions.hex_86.hex_a7.Def_MIPRE_Foundations_LowDegree_BinaryKernel
import Definitions.hex_0e.hex_81.Def_MIPRE_Foundations_Introspection_AuxiliaryCanonicalProgram

open MIPRE
open MIPRE.Introspection
open MIPRE.Introspection.AuxiliaryCanonical
open MIPRE.Cost MIPRE.Cost.PolyTimeFun MIPRE.LowDegree.BinaryLinear
open Finset Submodule Module
variable {n t : ℕ}

theorem MIPRE.Introspection.AuxiliaryCanonical.canonicalProg_correct (vs : List (Fin n → ZMod 2)) (v : Fin n → ZMod 2) :
    canonicalProg (vs.map vectorBits,vectorBits v) =
      vectorBits (CL.canonLin (Submodule.span (ZMod 2) {x | x ∈ vs}) v) := by sorry
