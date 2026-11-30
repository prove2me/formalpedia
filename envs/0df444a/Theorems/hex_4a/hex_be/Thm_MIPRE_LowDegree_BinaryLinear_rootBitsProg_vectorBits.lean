-- Prove2me | Theorems.hex_4a.hex_be.Thm_MIPRE_LowDegree_BinaryLinear_rootBitsProg_vectorBits
-- name    : MIPRE.LowDegree.BinaryLinear.rootBitsProg_vectorBits
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-17T02:53:28.416715+00:00
-- url     : https://prove2.me/theorems/4abe84aa-e5f3-4abd-b050-70a14ea442d6
-- title:
--   The coefficient square-root program uses doubled indices also for Fin k coordinates
-- statement:
--   A statement of the module `MIPRE.Foundations.LowDegree.BinaryCirculantProg` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). # Executable circulant matrices and their inverse square roots
--
--   The coefficient square-root program uses doubled indices also for `Fin k` coordinates.
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.LowDegree
--   open MIPRE.LowDegree.BinaryLinear
--   open MIPRE.Cost MIPRE.Cost.PolyTimeFun
--
--   theorem MIPRE.LowDegree.BinaryLinear.rootBitsProg_vectorBits {k : ℕ} [NeZero k] (hk : Odd k) (v : Fin k → ZMod 2) :
--       rootBitsProg (vectorBits v) = vectorBits (fun i => v (i + i))
--   ```
--
--   **Formalization Note** `MIPRE.LowDegree.BinaryLinear.rootBitsProg_vectorBits` is declared in `MIPRE/Foundations/LowDegree/BinaryCirculantProg.lean`, lines 103–121. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/LowDegree/BinaryCirculantProg.lean#L103-L121; blueprint lem:effective-normal-selfdualization

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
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
import Definitions.hex_78.hex_12.Def_MIPRE_Foundations_LowDegree_BinaryMatrixInverse
import Definitions.hex_80.hex_ad.Def_MIPRE_Foundations_LowDegree_SelfDualize
import Definitions.hex_a6.hex_10.Def_MIPRE_Foundations_LowDegree_BinarySquareRoot
import Definitions.hex_15.hex_3f.Def_MIPRE_Foundations_LowDegree_BinaryCirculant
import Definitions.hex_6f.hex_d0.Def_MIPRE_Foundations_Cost_Iterates
import Definitions.hex_18.hex_da.Def_MIPRE_Foundations_LowDegree_BinaryCirculantProg
import Definitions.hex_9f.hex_77.Def_MIPRE_Foundations_LowDegree_BinaryCirculantProg_B

open MIPRE
open MIPRE.LowDegree
open MIPRE.LowDegree.BinaryLinear
open MIPRE.Cost MIPRE.Cost.PolyTimeFun

theorem MIPRE.LowDegree.BinaryLinear.rootBitsProg_vectorBits {k : ℕ} [NeZero k] (hk : Odd k) (v : Fin k → ZMod 2) :
    rootBitsProg (vectorBits v) = vectorBits (fun i => v (i + i)) := by sorry
