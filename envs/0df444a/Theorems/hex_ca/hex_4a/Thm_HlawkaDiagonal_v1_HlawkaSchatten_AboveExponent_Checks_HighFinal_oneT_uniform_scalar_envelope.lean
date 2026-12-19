-- Prove2me | Theorems.hex_ca.hex_4a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_oneT_uniform_scalar_envelope
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal.oneT_uniform_scalar_envelope
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T04:32:46.55557+00:00
-- url     : https://prove2.me/theorems/ca4a6391-4938-54f8-86fb-898748b58c14
-- title:
--   oneT_uniform_scalar_envelope
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.Checks.HighFinal.oneT_uniform_scalar_envelope.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/HighFinal/HigherUniformSupport.lean; Git blob 0d9a327364439e109439190b29655d58e7945413; source SHA-256 3e7dabfcf0421d9346e18c112fdd80562f77272c2d33306e6dd054781474a43e; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_7b.hex_3d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_OneTResponse
import Definitions.hex_88.hex_b6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_OneTResponseSupport
import Definitions.hex_7d.hex_ab.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherNodeCoverage
import Definitions.hex_82.hex_a6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherNodes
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
import Theorems.hex_bc.hex_50.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_support_cell_metadata
import Theorems.hex_22.hex_13.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_support_cells_cover
import Theorems.hex_8d.hex_51.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_support_node_quadratic_reserve
import Theorems.hex_2c.hex_b1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_support_parameter_domain
import Theorems.hex_5f.hex_2b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_support_quadratic_coefficient_nonneg
import Theorems.hex_74.hex_fe.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_convex_le_quadratic_of_endpoint_reserve
import Theorems.hex_17.hex_c3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_support_interpolate_i
import Theorems.hex_de.hex_a5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_positiveColumnResponse_le_support
import Theorems.hex_11.hex_39.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_positiveColumnResponse_mono_exponent
import Theorems.hex_5b.hex_b9.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_positiveColumnSupport_affine_convex
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal

/-- Original estimate(7), with all finite comparisons and both closed interpolations discharged. -/
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal.oneT_uniform_scalar_envelope (row : Fin 6) {s x i t : ℝ}
    (hs : 1 < s) (hsU : s ≤ ((parameterAt row).U : ℝ))
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hi : i ∈ Set.Icc (0 : ℝ) ((parameterAt row).v : ℝ))
    (hxt : x ≤ t) :
    let P := parameterAt row
    let rho := (P.L : ℝ) - ((P.k : ℝ) - i) * (1 - x)
    positiveColumnResponse s x t ≤ 1 - (P.L : ℝ) + (P.D : ℝ) + rho * x +
      ((P.L : ℝ) - rho) * t + (1 - rho * x) * (i / ((P.h : ℝ) * (P.U : ℝ))) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
