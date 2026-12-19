-- Prove2me | Theorems.hex_73.hex_b1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_prefix_542
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate.prefix_542
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T11:23:59.115877+00:00
-- url     : https://prove2.me/theorems/73b1117f-9231-5859-902c-1e806a27bc4b
-- title:
--   prefix_542
-- statement:
--   The unchanged original evaluation prefix theorem; a bounded source-proof chunk.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/ProjectedEndpointEvaluationBlock02.lean; Git blob 472d5a71a75c5c76afa05f1d15b05e1e46a7ce3d; source SHA-256 4731cd73e9a20392f1fad98aa348e0520daf5acd04b60b6613b3af75ceede252; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declarations; mechanical namespace/import port only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_e8.hex_c8.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedCoefficientTemplate
import Definitions.hex_29.hex_06.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedEndpointTemplate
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
import Theorems.hex_8d.hex_3d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_prefix_522
import Theorems.hex_af.hex_90.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_SourceTemplate_source_evalGraph_append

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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate.prefix_542 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 542) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu), (v522 B thetaQ Dq p tau mu), (v523 B thetaQ Dq p tau mu), (v524 B thetaQ Dq p tau mu), (v525 B thetaQ Dq p tau mu), (v526 B thetaQ Dq p tau mu), (v527 B thetaQ Dq p tau mu), (v528 B thetaQ Dq p tau mu), (v529 B thetaQ Dq p tau mu), (v530 B thetaQ Dq p tau mu), (v531 B thetaQ Dq p tau mu), (v532 B thetaQ Dq p tau mu), (v533 B thetaQ Dq p tau mu), (v534 B thetaQ Dq p tau mu), (v535 B thetaQ Dq p tau mu), (v536 B thetaQ Dq p tau mu), (v537 B thetaQ Dq p tau mu), (v538 B thetaQ Dq p tau mu), (v539 B thetaQ Dq p tau mu), (v540 B thetaQ Dq p tau mu), (v541 B thetaQ Dq p tau mu)]) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
