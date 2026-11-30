-- Prove2me | Theorems.hex_95.hex_1d.Thm_LiCriterion_li_single_term_bound
-- name    : LiCriterion.li_single_term_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:37.745107+00:00
-- url     : https://prove2.me/theorems/951d3450-4a2f-4f58-b209-64ab289e3d9b
-- title:
--   Li Criterion: li single term bound
-- statement:
--   Uniform bound for a single Li-term on a smaller disk.
--
--   If `0 < r₀ < r < 1` and `ball 0 r` avoids every pole `1 - 1 / ρ`, then on the smaller
--   ball `‖z‖ < r₀` we have a uniform bound
--   `‖1/(1-z) - 1 / (1 - 1 / ρ - z)‖ ≤ C / ‖ρ‖` with `C` depending only on `r₀` and `r`.
--
--   We take `C = 1 / ((1 - r₀) * (r - r₀))`, using
--   `‖1 - z‖ ≥ 1 - r₀` and `‖(1 - 1 / ρ) - z‖ ≥ r - r₀`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Basic.lean#L136-L220
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Basic.lean#L136-L220

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import Definitions.hex_ad.hex_7c.Def_Lc_XiZeros
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne
import Definitions.hex_a4.hex_43.Def_Lc_LiCriterion_Pringsheim
import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion

theorem LiCriterion.li_single_term_bound (r₀ r : ℝ) (_hr₀ : 0 < r₀) (hr₀_lt_r : r₀ < r) (hr_lt_one : r < 1)
    (havoid : ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ ρ : NontrivialZero, z ≠ 1 - 1/(ρ.val)) :
  ∃ C : ℝ, 0 < C ∧ ∀ ρ : NontrivialZero, ∀ z : ℂ,
    ‖z‖ < r₀ →
    ‖(1 / (1 - z) - 1 / (1 - 1/(ρ.val) - z))‖ ≤ C / ‖ρ.val‖ := by sorry
