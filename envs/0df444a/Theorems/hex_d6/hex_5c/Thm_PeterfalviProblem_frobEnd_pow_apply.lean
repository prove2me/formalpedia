-- Prove2me | Theorems.hex_d6.hex_5c.Thm_PeterfalviProblem_frobEnd_pow_apply
-- name    : PeterfalviProblem.frobEnd_pow_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:32:49.60302+00:00
-- url     : https://prove2.me/theorems/d65cb9b7-d00f-51ad-a0d4-312e362190cb
-- title:
--   Peterfalvi Problem: frob End pow apply
-- statement:
--   The Peterfalvi Problem construction uses the frob End pow apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Algebra/FrobeniusCyclicModule.lean#L42-L47
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Algebra/FrobeniusCyclicModule.lean#L42-L47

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

theorem PeterfalviProblem.frobEnd_pow_apply (j : ℕ) (y : GaloisField p q) :
    (frobEnd p q ^ j) y = y ^ p ^ j := by sorry
