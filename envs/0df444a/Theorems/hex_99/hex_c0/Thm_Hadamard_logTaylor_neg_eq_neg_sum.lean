-- Prove2me | Theorems.hex_99.hex_c0.Thm_Hadamard_logTaylor_neg_eq_neg_sum
-- name    : Hadamard.logTaylor_neg_eq_neg_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:48:00.545463+00:00
-- url     : https://prove2.me/theorems/99c06b3b-051f-4ae3-89e2-09c97e7387d1
-- title:
--   Hadamard: log Taylor neg eq neg sum
-- statement:
--   The Hadamard construction uses the log Taylor neg eq neg sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L1642-L1689
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L1642-L1689

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Algebra.Polynomial.Degree.Defs
import Definitions.hex_31.hex_26.Def_FunctionsOfOneComplexVariable_EntireLog
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard

theorem Hadamard.logTaylor_neg_eq_neg_sum (h : ℕ) (z : ℂ) :
    logTaylor (h + 1) (-z) = -∑ k ∈ Finset.range h, z ^ (k + 1) / (k + 1) := by sorry
