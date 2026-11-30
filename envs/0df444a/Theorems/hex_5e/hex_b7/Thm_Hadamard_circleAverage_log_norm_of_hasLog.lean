-- Prove2me | Theorems.hex_5e.hex_b7.Thm_Hadamard_circleAverage_log_norm_of_hasLog
-- name    : Hadamard.circleAverage_log_norm_of_hasLog
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:58:07.738067+00:00
-- url     : https://prove2.me/theorems/5eb7e493-c1fa-4df8-9910-a4b681df3712
-- title:
--   Hadamard: circle Average log norm of has Log
-- statement:
--   If a branch `g` of the logarithm exists on the closed disk, the circle average of `log ‖f‖`
--   equals `log ‖f(0)‖`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L1149-L1191
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L1149-L1191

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

theorem Hadamard.circleAverage_log_norm_of_hasLog
    (f : ℂ → ℂ) (g : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hg : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) R))
    (hexp : ∀ z, ‖z‖ ≤ R → f z = Complex.exp (g z)) :
    Real.circleAverage (fun z : ℂ => Real.log ‖f z‖) 0 R = Real.log ‖f 0‖ := by sorry
