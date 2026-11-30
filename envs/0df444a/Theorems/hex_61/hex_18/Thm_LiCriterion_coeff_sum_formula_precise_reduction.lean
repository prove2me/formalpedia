-- Prove2me | Theorems.hex_61.hex_18.Thm_LiCriterion_coeff_sum_formula_precise_reduction
-- name    : LiCriterion.coeff_sum_formula_precise_reduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:03:56.940603+00:00
-- url     : https://prove2.me/theorems/611844b4-1abc-4048-a040-8a577cb31d11
-- title:
--   Li Criterion: coeff sum formula precise reduction
-- statement:
--   The Li Criterion construction uses the coeff sum formula precise reduction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Basic.lean#L4063-L4169
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Basic.lean#L4063-L4169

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

theorem LiCriterion.coeff_sum_formula_precise_reduction (n : ℕ)
    (T : ℕ → Finset NontrivialZero) (monoT : Monotone T)
    (cover : (⋃ n, (T n : Set NontrivialZero)) = Set.univ)
    (hunif : ∃ r > 0,
      AnalyticOnNhd ℂ (logDeriv (fun z => riemannXi (1 / (1 - z)))) (Metric.ball 0 r) ∧
      (∀ n, AnalyticOnNhd ℂ
        (logDeriv (fun z => (∏ ρ ∈ (T n).image (fun ρ => ρ.val), (1 - (1 / (1 - z)) / ρ))))
        (Metric.ball 0 r)) ∧
      TendstoUniformlyOn (fun n z =>
        logDeriv (fun w => (∏ ρ ∈ (T n).image (fun ρ => ρ.val), (1 - (1 / (1 - w)) / ρ))) z)
        (logDeriv (fun z => riemannXi (1 / (1 - z)))) atTop (Metric.ball 0 r))
    (hsum : Summable (fun ρ : NontrivialZero =>
      (1 - (1 - 1/(ρ.val)) ^ (-(n+1 : ℤ))))) :
    taylorCoeff riemannXi n
      = ∑' ρ : NontrivialZero, (1 - (1 - 1/(ρ.val)) ^ (-(n+1 : ℤ))) := by sorry
