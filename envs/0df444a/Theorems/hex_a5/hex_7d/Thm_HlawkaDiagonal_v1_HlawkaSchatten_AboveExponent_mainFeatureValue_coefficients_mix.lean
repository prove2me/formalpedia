-- Prove2me | Theorems.hex_a5.hex_7d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_mainFeatureValue_coefficients_mix
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.mainFeatureValue_coefficients_mix
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-17T22:25:47.104665+00:00
-- url     : https://prove2.me/theorems/a57d878b-d231-5ed4-b168-05d62e050029
-- title:
--   mainFeatureValue_coefficients_mix
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.mainFeatureValue_coefficients_mix.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Geometry/MainSupportAffine.lean; Git blob cfd13f870105d0b5e9ea5dba5b2afcd80895081e; source SHA-256 09255f452067d8a2afd48778ba85807e2c23ca2c1360faca0b3cd71f81e4fa25; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_7f.hex_3e.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainSupportAffine
import Definitions.hex_78.hex_e3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainSupportCoefficients
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original fixed-theta vertex combination is a common primal identity, not a dual interpolation. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.mainFeatureValue_coefficients_mix {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (n : ι → Fin 3 → ℝ) (u : ι → ℝ) (theta : Fin 3 → ℝ)
    (e : ι → Fin 4 → ℝ) (F : Fin 4 → Fin 3 → ℝ) (B : Fin 4 → ℝ)
    (hw : (∑ v, w v) = 1) :
    mainFeatureValue
      (mainSupportCoefficient (fun k => ∑ v, w v * n v k) theta (∑ v, w v * u v))
      F (fun j => ∑ v, w v * e v j) B =
        ∑ v, w v * mainFeatureValue (mainSupportCoefficient (n v) theta (u v)) F (e v) B := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
