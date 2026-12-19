-- Prove2me | Theorems.hex_52.hex_c9.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_prefix_822
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate.prefix_822
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T11:52:55.388338+00:00
-- url     : https://prove2.me/theorems/52c9b18b-86aa-522e-a837-2e5eae7b6a86
-- title:
--   prefix_822
-- statement:
--   The unchanged pinned theorem HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate.prefix_822. Unexported helpers remain inside this solution.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/ProjectedEndpointEvaluationBlock16.lean; Git blob 0d7d7409328b7c45bf06c089c99b6cc479cdee50; source SHA-256 b1179614e77d4c35e770c4233801a2cebf57276dc10b8527fd7cb8afc1cb319d; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declarations with audited helpers private; mechanical namespace/import/public-data qualification only.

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
import Theorems.hex_61.hex_e1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedEndpointTemplate_prefix_742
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate.prefix_822 (B : Fin 830 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 822) = some (ProjectedCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v503 B thetaQ Dq p tau mu), (v504 B thetaQ Dq p tau mu), (v505 B thetaQ Dq p tau mu), (v506 B thetaQ Dq p tau mu), (v507 B thetaQ Dq p tau mu), (v508 B thetaQ Dq p tau mu), (v509 B thetaQ Dq p tau mu), (v510 B thetaQ Dq p tau mu), (v511 B thetaQ Dq p tau mu), (v512 B thetaQ Dq p tau mu), (v513 B thetaQ Dq p tau mu), (v514 B thetaQ Dq p tau mu), (v515 B thetaQ Dq p tau mu), (v516 B thetaQ Dq p tau mu), (v517 B thetaQ Dq p tau mu), (v518 B thetaQ Dq p tau mu), (v519 B thetaQ Dq p tau mu), (v520 B thetaQ Dq p tau mu), (v521 B thetaQ Dq p tau mu), (v522 B thetaQ Dq p tau mu), (v523 B thetaQ Dq p tau mu), (v524 B thetaQ Dq p tau mu), (v525 B thetaQ Dq p tau mu), (v526 B thetaQ Dq p tau mu), (v527 B thetaQ Dq p tau mu), (v528 B thetaQ Dq p tau mu), (v529 B thetaQ Dq p tau mu), (v530 B thetaQ Dq p tau mu), (v531 B thetaQ Dq p tau mu), (v532 B thetaQ Dq p tau mu), (v533 B thetaQ Dq p tau mu), (v534 B thetaQ Dq p tau mu), (v535 B thetaQ Dq p tau mu), (v536 B thetaQ Dq p tau mu), (v537 B thetaQ Dq p tau mu), (v538 B thetaQ Dq p tau mu), (v539 B thetaQ Dq p tau mu), (v540 B thetaQ Dq p tau mu), (v541 B thetaQ Dq p tau mu), (v542 B thetaQ Dq p tau mu), (v543 B thetaQ Dq p tau mu), (v544 B thetaQ Dq p tau mu), (v545 B thetaQ Dq p tau mu), (v546 B thetaQ Dq p tau mu), (v547 B thetaQ Dq p tau mu), (v548 B thetaQ Dq p tau mu), (v549 B thetaQ Dq p tau mu), (v550 B thetaQ Dq p tau mu), (v551 B thetaQ Dq p tau mu), (v552 B thetaQ Dq p tau mu), (v553 B thetaQ Dq p tau mu), (v554 B thetaQ Dq p tau mu), (v555 B thetaQ Dq p tau mu), (v556 B thetaQ Dq p tau mu), (v557 B thetaQ Dq p tau mu), (v558 B thetaQ Dq p tau mu), (v559 B thetaQ Dq p tau mu), (v560 B thetaQ Dq p tau mu), (v561 B thetaQ Dq p tau mu), (v562 B thetaQ Dq p tau mu), (v563 B thetaQ Dq p tau mu), (v564 B thetaQ Dq p tau mu), (v565 B thetaQ Dq p tau mu), (v566 B thetaQ Dq p tau mu), (v567 B thetaQ Dq p tau mu), (v568 B thetaQ Dq p tau mu), (v569 B thetaQ Dq p tau mu), (v570 B thetaQ Dq p tau mu), (v571 B thetaQ Dq p tau mu), (v572 B thetaQ Dq p tau mu), (v573 B thetaQ Dq p tau mu), (v574 B thetaQ Dq p tau mu), (v575 B thetaQ Dq p tau mu), (v576 B thetaQ Dq p tau mu), (v577 B thetaQ Dq p tau mu), (v578 B thetaQ Dq p tau mu), (v579 B thetaQ Dq p tau mu), (v580 B thetaQ Dq p tau mu), (v581 B thetaQ Dq p tau mu), (v582 B thetaQ Dq p tau mu), (v583 B thetaQ Dq p tau mu), (v584 B thetaQ Dq p tau mu), (v585 B thetaQ Dq p tau mu), (v586 B thetaQ Dq p tau mu), (v587 B thetaQ Dq p tau mu), (v588 B thetaQ Dq p tau mu), (v589 B thetaQ Dq p tau mu), (v590 B thetaQ Dq p tau mu), (v591 B thetaQ Dq p tau mu), (v592 B thetaQ Dq p tau mu), (v593 B thetaQ Dq p tau mu), (v594 B thetaQ Dq p tau mu), (v595 B thetaQ Dq p tau mu), (v596 B thetaQ Dq p tau mu), (v597 B thetaQ Dq p tau mu), (v598 B thetaQ Dq p tau mu), (v599 B thetaQ Dq p tau mu), (v600 B thetaQ Dq p tau mu), (v601 B thetaQ Dq p tau mu), (v602 B thetaQ Dq p tau mu), (v603 B thetaQ Dq p tau mu), (v604 B thetaQ Dq p tau mu), (v605 B thetaQ Dq p tau mu), (v606 B thetaQ Dq p tau mu), (v607 B thetaQ Dq p tau mu), (v608 B thetaQ Dq p tau mu), (v609 B thetaQ Dq p tau mu), (v610 B thetaQ Dq p tau mu), (v611 B thetaQ Dq p tau mu), (v612 B thetaQ Dq p tau mu), (v613 B thetaQ Dq p tau mu), (v614 B thetaQ Dq p tau mu), (v615 B thetaQ Dq p tau mu), (v616 B thetaQ Dq p tau mu), (v617 B thetaQ Dq p tau mu), (v618 B thetaQ Dq p tau mu), (v619 B thetaQ Dq p tau mu), (v620 B thetaQ Dq p tau mu), (v621 B thetaQ Dq p tau mu), (v622 B thetaQ Dq p tau mu), (v623 B thetaQ Dq p tau mu), (v624 B thetaQ Dq p tau mu), (v625 B thetaQ Dq p tau mu), (v626 B thetaQ Dq p tau mu), (v627 B thetaQ Dq p tau mu), (v628 B thetaQ Dq p tau mu), (v629 B thetaQ Dq p tau mu), (v630 B thetaQ Dq p tau mu), (v631 B thetaQ Dq p tau mu), (v632 B thetaQ Dq p tau mu), (v633 B thetaQ Dq p tau mu), (v634 B thetaQ Dq p tau mu), (v635 B thetaQ Dq p tau mu), (v636 B thetaQ Dq p tau mu), (v637 B thetaQ Dq p tau mu), (v638 B thetaQ Dq p tau mu), (v639 B thetaQ Dq p tau mu), (v640 B thetaQ Dq p tau mu), (v641 B thetaQ Dq p tau mu), (v642 B thetaQ Dq p tau mu), (v643 B thetaQ Dq p tau mu), (v644 B thetaQ Dq p tau mu), (v645 B thetaQ Dq p tau mu), (v646 B thetaQ Dq p tau mu), (v647 B thetaQ Dq p tau mu), (v648 B thetaQ Dq p tau mu), (v649 B thetaQ Dq p tau mu), (v650 B thetaQ Dq p tau mu), (v651 B thetaQ Dq p tau mu), (v652 B thetaQ Dq p tau mu), (v653 B thetaQ Dq p tau mu), (v654 B thetaQ Dq p tau mu), (v655 B thetaQ Dq p tau mu), (v656 B thetaQ Dq p tau mu), (v657 B thetaQ Dq p tau mu), (v658 B thetaQ Dq p tau mu), (v659 B thetaQ Dq p tau mu), (v660 B thetaQ Dq p tau mu), (v661 B thetaQ Dq p tau mu), (v662 B thetaQ Dq p tau mu), (v663 B thetaQ Dq p tau mu), (v664 B thetaQ Dq p tau mu), (v665 B thetaQ Dq p tau mu), (v666 B thetaQ Dq p tau mu), (v667 B thetaQ Dq p tau mu), (v668 B thetaQ Dq p tau mu), (v669 B thetaQ Dq p tau mu), (v670 B thetaQ Dq p tau mu), (v671 B thetaQ Dq p tau mu), (v672 B thetaQ Dq p tau mu), (v673 B thetaQ Dq p tau mu), (v674 B thetaQ Dq p tau mu), (v675 B thetaQ Dq p tau mu), (v676 B thetaQ Dq p tau mu), (v677 B thetaQ Dq p tau mu), (v678 B thetaQ Dq p tau mu), (v679 B thetaQ Dq p tau mu), (v680 B thetaQ Dq p tau mu), (v681 B thetaQ Dq p tau mu), (v682 B thetaQ Dq p tau mu), (v683 B thetaQ Dq p tau mu), (v684 B thetaQ Dq p tau mu), (v685 B thetaQ Dq p tau mu), (v686 B thetaQ Dq p tau mu), (v687 B thetaQ Dq p tau mu), (v688 B thetaQ Dq p tau mu), (v689 B thetaQ Dq p tau mu), (v690 B thetaQ Dq p tau mu), (v691 B thetaQ Dq p tau mu), (v692 B thetaQ Dq p tau mu), (v693 B thetaQ Dq p tau mu), (v694 B thetaQ Dq p tau mu), (v695 B thetaQ Dq p tau mu), (v696 B thetaQ Dq p tau mu), (v697 B thetaQ Dq p tau mu), (v698 B thetaQ Dq p tau mu), (v699 B thetaQ Dq p tau mu), (v700 B thetaQ Dq p tau mu), (v701 B thetaQ Dq p tau mu), (v702 B thetaQ Dq p tau mu), (v703 B thetaQ Dq p tau mu), (v704 B thetaQ Dq p tau mu), (v705 B thetaQ Dq p tau mu), (v706 B thetaQ Dq p tau mu), (v707 B thetaQ Dq p tau mu), (v708 B thetaQ Dq p tau mu), (v709 B thetaQ Dq p tau mu), (v710 B thetaQ Dq p tau mu), (v711 B thetaQ Dq p tau mu), (v712 B thetaQ Dq p tau mu), (v713 B thetaQ Dq p tau mu), (v714 B thetaQ Dq p tau mu), (v715 B thetaQ Dq p tau mu), (v716 B thetaQ Dq p tau mu), (v717 B thetaQ Dq p tau mu), (v718 B thetaQ Dq p tau mu), (v719 B thetaQ Dq p tau mu), (v720 B thetaQ Dq p tau mu), (v721 B thetaQ Dq p tau mu), (v722 B thetaQ Dq p tau mu), (v723 B thetaQ Dq p tau mu), (v724 B thetaQ Dq p tau mu), (v725 B thetaQ Dq p tau mu), (v726 B thetaQ Dq p tau mu), (v727 B thetaQ Dq p tau mu), (v728 B thetaQ Dq p tau mu), (v729 B thetaQ Dq p tau mu), (v730 B thetaQ Dq p tau mu), (v731 B thetaQ Dq p tau mu), (v732 B thetaQ Dq p tau mu), (v733 B thetaQ Dq p tau mu), (v734 B thetaQ Dq p tau mu), (v735 B thetaQ Dq p tau mu), (v736 B thetaQ Dq p tau mu), (v737 B thetaQ Dq p tau mu), (v738 B thetaQ Dq p tau mu), (v739 B thetaQ Dq p tau mu), (v740 B thetaQ Dq p tau mu), (v741 B thetaQ Dq p tau mu), (v742 B thetaQ Dq p tau mu), (v743 B thetaQ Dq p tau mu), (v744 B thetaQ Dq p tau mu), (v745 B thetaQ Dq p tau mu), (v746 B thetaQ Dq p tau mu), (v747 B thetaQ Dq p tau mu), (v748 B thetaQ Dq p tau mu), (v749 B thetaQ Dq p tau mu), (v750 B thetaQ Dq p tau mu), (v751 B thetaQ Dq p tau mu), (v752 B thetaQ Dq p tau mu), (v753 B thetaQ Dq p tau mu), (v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu), (v794 B thetaQ Dq p tau mu), (v795 B thetaQ Dq p tau mu), (v796 B thetaQ Dq p tau mu), (v797 B thetaQ Dq p tau mu), (v798 B thetaQ Dq p tau mu), (v799 B thetaQ Dq p tau mu), (v800 B thetaQ Dq p tau mu), (v801 B thetaQ Dq p tau mu), (v802 B thetaQ Dq p tau mu), (v803 B thetaQ Dq p tau mu), (v804 B thetaQ Dq p tau mu), (v805 B thetaQ Dq p tau mu), (v806 B thetaQ Dq p tau mu), (v807 B thetaQ Dq p tau mu), (v808 B thetaQ Dq p tau mu), (v809 B thetaQ Dq p tau mu), (v810 B thetaQ Dq p tau mu), (v811 B thetaQ Dq p tau mu), (v812 B thetaQ Dq p tau mu), (v813 B thetaQ Dq p tau mu), (v814 B thetaQ Dq p tau mu), (v815 B thetaQ Dq p tau mu), (v816 B thetaQ Dq p tau mu), (v817 B thetaQ Dq p tau mu), (v818 B thetaQ Dq p tau mu), (v819 B thetaQ Dq p tau mu), (v820 B thetaQ Dq p tau mu), (v821 B thetaQ Dq p tau mu)]) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
