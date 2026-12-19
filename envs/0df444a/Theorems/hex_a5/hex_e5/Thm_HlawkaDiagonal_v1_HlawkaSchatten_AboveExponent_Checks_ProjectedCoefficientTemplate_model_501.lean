-- Prove2me | Theorems.hex_a5.hex_e5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_model_501
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate.model_501
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T10:42:26.225419+00:00
-- url     : https://prove2.me/theorems/a5e5a71a-7d36-586f-8c45-baad49f8a6c6
-- title:
--   model_501
-- statement:
--   The unchanged pinned theorem HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate.model_501. Unexported helpers remain inside this solution.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/ProjectedCoefficientMathematics.lean; Git blob 961f537377b79d5b83a20827bf4a4fdd3fdcb8a4; source SHA-256 c21dc0e9cddf3c52cf8390c889ec65e01597fb49695126d5c4217be9d9c5ae93; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declarations with audited helpers private; mechanical namespace/import/public-data qualification only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_ff.hex_86.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedCoefficientMathematics
import Definitions.hex_e8.hex_c8.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedCoefficientTemplate
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.Compact

set_option autoImplicit false
open scoped BigOperators Topology ContDiff
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate.model_501 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    v501 B thetaQ p tau mu = min (lo B 242) (lo B 377) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
