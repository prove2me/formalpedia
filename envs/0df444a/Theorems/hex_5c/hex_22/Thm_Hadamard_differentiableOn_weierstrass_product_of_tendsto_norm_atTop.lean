-- Prove2me | Theorems.hex_5c.hex_22.Thm_Hadamard_differentiableOn_weierstrass_product_of_tendsto_norm_atTop
-- name    : Hadamard.differentiableOn_weierstrass_product_of_tendsto_norm_atTop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:36:09.604082+00:00
-- url     : https://prove2.me/theorems/5c22f5ab-9c85-570e-b94f-3d9959727742
-- title:
--   Hadamard: differentiable On weierstrass product of tendsto norm at Top
-- statement:
--   The Hadamard construction uses the differentiable On weierstrass product of tendsto norm at Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L2192-L2223
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/Basic.lean#L2192-L2223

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

theorem Hadamard.differentiableOn_weierstrass_product_of_tendsto_norm_atTop
    (a : ℕ → ℂ) (p : ℕ → ℕ)
    (ha : Tendsto (fun n ↦ ‖a n‖) atTop atTop)
    (hsum : ∀ R : ℝ, 0 < R → Summable (fun n ↦ (R / ‖a n‖) ^ (p n + 1))) :
    DifferentiableOn ℂ (fun z : ℂ => ∏' n, weierstrass_E (p n) (z / a n)) (Set.univ : Set ℂ) := by sorry
