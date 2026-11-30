-- Prove2me | Theorems.hex_8a.hex_a2.Thm_PeterfalviProblem_aeval_frobEnd_apply
-- name    : PeterfalviProblem.aeval_frobEnd_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:32:52.95782+00:00
-- url     : https://prove2.me/theorems/8aa2fcc8-7f82-5fec-a470-8a11741eb81f
-- title:
--   Peterfalvi Problem: aeval frob End apply
-- statement:
--   A polynomial `c` acts by `y ↦ ∑ⱼ cⱼ y^{pʲ}`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Algebra/FrobeniusCyclicModule.lean#L58-L64
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Algebra/FrobeniusCyclicModule.lean#L58-L64

import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.AnnihilatingPolynomial
import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
set_option autoImplicit false
open PeterfalviProblem
open Polynomial
variable (p q : ℕ) [Fact p.Prime]

theorem PeterfalviProblem.aeval_frobEnd_apply (c : (ZMod p)[X]) (y : GaloisField p q) :
    aeval (frobEnd p q) c y
      = ∑ j ∈ Finset.range (c.natDegree + 1), (c.coeff j).val • y ^ p ^ j := by sorry
