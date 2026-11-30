-- Prove2me | Theorems.hex_49.hex_be.Thm_Hadamard_maxModulus_mono_of_differentiable
-- name    : Hadamard.maxModulus_mono_of_differentiable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:33:56.637093+00:00
-- url     : https://prove2.me/theorems/49bea247-a050-4628-9cfd-3b98871aa837
-- title:
--   Hadamard: max Modulus mono of differentiable
-- statement:
--   The maximum modulus `M(f,r)` is monotone in `r` for entire functions.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L151-L158
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L151-L158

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

theorem Hadamard.maxModulus_mono_of_differentiable (f : ℂ → ℂ) (hf : Differentiable ℂ f) {r R : ℝ}
    (hR : 0 < R) (hr : 0 ≤ r) (h : r ≤ R) : maxModulus f r ≤ maxModulus f R := by sorry
