-- Prove2me | Theorems.hex_77.hex_93.Thm_Hadamard_maxModulus_subseq_bound_of_order
-- name    : Hadamard.maxModulus_subseq_bound_of_order
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:06:22.9962+00:00
-- url     : https://prove2.me/theorems/77935348-d502-4a0b-9c4f-f08278284dbc
-- title:
--   Hadamard: max Modulus subseq bound of order
-- statement:
--   From `order f = ρ`, one can choose radii along which the maximal modulus is bounded
--   by `exp(r^(ρ+ε))`. This is the standard subsequence extraction from the `limsup` definition.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L190-L271
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L190-L271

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

theorem Hadamard.maxModulus_subseq_bound_of_order (f : ℂ → ℂ) (ρ : ℝ) (ε : ℝ) (hε : 0 < ε)
    (hord : order f = ρ)
    (hu_bdd : IsBoundedUnder (· ≤ ·) atTop (fun r : ℝ =>
      if r > 0 ∧ maxModulus f r > 1 then
        Real.log (Real.log (maxModulus f r)) / Real.log r
      else 0)) :
    ∃ r0 : ℕ → ℝ, Filter.Tendsto r0 atTop atTop ∧ (∀ n, 0 < r0 n) ∧
      ∀ n, maxModulus f (r0 n) ≤ Real.exp ((r0 n) ^ (ρ + ε)) := by sorry
