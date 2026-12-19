-- Prove2me | Theorems.hex_b7.hex_68.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_prefix_80
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate.prefix_80
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T10:48:46.828662+00:00
-- url     : https://prove2.me/theorems/b768e88a-d901-515f-ba87-b75014bd293b
-- title:
--   prefix_80
-- statement:
--   The unchanged pinned theorem HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate.prefix_80. Unexported helpers remain inside this solution.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/ProjectedCoefficientEvaluationBlock04.lean; Git blob 6514449cc0fa5d2d0b796f604c81c50694bf8924; source SHA-256 91d01239b603e4f5eaf83eab733faa87d4c592a406daeb673c3b5372f9ee264c; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declarations with audited helpers private; mechanical namespace/import/public-data qualification only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_d0.hex_83.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointNormalizedValues541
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate.prefix_80 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 80) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu), (EndpointNormalizedModel541.v39 p tau mu), (EndpointNormalizedModel541.v40 p tau mu), (EndpointNormalizedModel541.v41 p tau mu), (EndpointNormalizedModel541.v42 p tau mu), (EndpointNormalizedModel541.v43 p tau mu), (EndpointNormalizedModel541.v44 p tau mu), (EndpointNormalizedModel541.v45 p tau mu), (EndpointNormalizedModel541.v46 p tau mu), (EndpointNormalizedModel541.v47 p tau mu), (EndpointNormalizedModel541.v48 p tau mu), (EndpointNormalizedModel541.v49 p tau mu), (EndpointNormalizedModel541.v50 p tau mu), (EndpointNormalizedModel541.v51 p tau mu), (EndpointNormalizedModel541.v52 p tau mu), (EndpointNormalizedModel541.v53 p tau mu), (EndpointNormalizedModel541.v54 p tau mu), (EndpointNormalizedModel541.v55 p tau mu), (EndpointNormalizedModel541.v56 p tau mu), (EndpointNormalizedModel541.v57 p tau mu), (EndpointNormalizedModel541.v58 p tau mu), (EndpointNormalizedModel541.v59 p tau mu), (EndpointNormalizedModel541.v60 p tau mu), (EndpointNormalizedModel541.v61 p tau mu), (EndpointNormalizedModel541.v62 p tau mu), (EndpointNormalizedModel541.v63 p tau mu), (EndpointNormalizedModel541.v64 p tau mu), (EndpointNormalizedModel541.v65 p tau mu), (EndpointNormalizedModel541.v66 p tau mu), (EndpointNormalizedModel541.v67 p tau mu), (EndpointNormalizedModel541.v68 p tau mu), (EndpointNormalizedModel541.v69 p tau mu), (EndpointNormalizedModel541.v70 p tau mu), (EndpointNormalizedModel541.v71 p tau mu), (EndpointNormalizedModel541.v72 p tau mu), (EndpointNormalizedModel541.v73 p tau mu), (EndpointNormalizedModel541.v74 p tau mu), (EndpointNormalizedModel541.v75 p tau mu), (EndpointNormalizedModel541.v76 p tau mu), (EndpointNormalizedModel541.v77 p tau mu), (EndpointNormalizedModel541.v78 p tau mu), (EndpointNormalizedModel541.v79 p tau mu)] := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
