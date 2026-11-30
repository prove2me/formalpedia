-- Prove2me | Theorems.hex_9d.hex_99.Thm_PeterfalviProblem_frobEnd_apply
-- name    : PeterfalviProblem.frobEnd_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:32:45.136945+00:00
-- url     : https://prove2.me/theorems/9d99c9d6-ed6f-5a88-bf19-eed2df7c539b
-- title:
--   Peterfalvi Problem: frob End apply
-- statement:
--   The Peterfalvi Problem construction uses the frob End apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Algebra/FrobeniusCyclicModule.lean#L39-L40
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Algebra/FrobeniusCyclicModule.lean#L39-L40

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

theorem PeterfalviProblem.frobEnd_apply (y : GaloisField p q) : frobEnd p q y = y ^ p := by sorry
