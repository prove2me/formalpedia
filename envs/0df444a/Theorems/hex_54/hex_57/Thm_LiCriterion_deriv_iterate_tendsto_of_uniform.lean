-- Prove2me | Theorems.hex_54.hex_57.Thm_LiCriterion_deriv_iterate_tendsto_of_uniform
-- name    : LiCriterion.deriv_iterate_tendsto_of_uniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:25:27.091799+00:00
-- url     : https://prove2.me/theorems/54572b65-2ffc-49a1-b4e4-366c3dd65200
-- title:
--   Li Criterion: deriv iterate tendsto of uniform
-- statement:
--   The Li Criterion construction uses the deriv iterate tendsto of uniform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Basic.lean#L3992-L4057
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Basic.lean#L3992-L4057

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

theorem LiCriterion.deriv_iterate_tendsto_of_uniform
    (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (n : ℕ)
    (hrpos : 0 < r)
    (han_partial : ∀ k, AnalyticOnNhd ℂ (f k) (Metric.ball z₀ r))
    (_han_limit : AnalyticOnNhd ℂ g (Metric.ball z₀ r))
    (hunif_conv : TendstoUniformlyOn f g atTop (Metric.ball z₀ r)) :
    Filter.Tendsto (fun k => (deriv^[n] (f k)) z₀ / n.factorial)
      atTop (𝓝 ((deriv^[n] g) z₀ / n.factorial)) := by sorry
