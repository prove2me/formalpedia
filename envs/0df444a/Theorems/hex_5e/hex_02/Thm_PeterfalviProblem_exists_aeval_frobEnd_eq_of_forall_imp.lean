-- Prove2me | Theorems.hex_5e.hex_02.Thm_PeterfalviProblem_exists_aeval_frobEnd_eq_of_forall_imp
-- name    : PeterfalviProblem.exists_aeval_frobEnd_eq_of_forall_imp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:32:58.129987+00:00
-- url     : https://prove2.me/theorems/5e02a69f-cd23-412f-9ad2-ea872588cdc8
-- title:
--   Peterfalvi Problem: exists aeval frob End eq of forall imp
-- statement:
--   If every polynomial that kills `S` also kills `S'`, then `S'` is a polynomial multiple of
--   `S`. This follows from the cyclicity of the module.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Algebra/FrobeniusCyclicModule.lean#L152-L206
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Algebra/FrobeniusCyclicModule.lean#L152-L206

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

theorem PeterfalviProblem.exists_aeval_frobEnd_eq_of_forall_imp (hq0 : q ≠ 0) {S S' : GaloisField p q}
    (hann : ∀ c : (ZMod p)[X],
      aeval (frobEnd p q) c S = 0 → aeval (frobEnd p q) c S' = 0) :
    ∃ a : (ZMod p)[X], aeval (frobEnd p q) a S = S' := by sorry
