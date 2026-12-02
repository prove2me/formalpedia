-- Prove2me | Theorems.hex_4e.hex_d4.Thm_UpperTheory_curve_picard_of_selmerPicard_of_modelCurve
-- name    : UpperTheory.curve_picard_of_selmerPicard_of_modelCurve
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:16:13.91815+00:00
-- url     : https://prove2.me/theorems/4ed42c86-f529-5b83-ae3e-b7ca4d24b8cc
-- title:
--   Upper Theory: curve picard of selmer Picard of model Curve
-- statement:
--   The Upper Theory construction uses the curve picard of selmer Picard of model Curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/CurvePicardOfSelmerPicardOfModelCurve.lean#L15-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/CurvePicardOfSelmerPicardOfModelCurve.lean#L15-L38

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_b0.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LeafPicCut
import Definitions.hex_55.hex_d0.Def_Development_EtaleCohomology_EtaleSheaves_LeafCurveVCut
import Definitions.hex_94.hex_fe.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsFunctionFieldFractionRingOfDedekindFiniteType
import Definitions.hex_b0.hex_bd.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsFunctionFieldAndChartsOfIsCurveOfIsUnit
import Definitions.hex_26.hex_de.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FiniteKummerSelmerOfCharts
import Definitions.hex_61.hex_da.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FiniteKummerSelmerOfFiniteExtension
import Definitions.hex_6e.hex_9a.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FinitePicTorsionOfFiniteKummerSelmer
import Definitions.hex_21.hex_14.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CurvePicardOfSelmerPicardOfModelCurve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GroundTheory.FunctionField UpperTheory.Et.Sel LateralTheory.E.E4
open scoped TensorProduct

theorem UpperTheory.curve_picard_of_selmerPicard_of_modelCurve :
    LateralTheory.E.LeafPicCut.LeafSelPic → LateralTheory.E.LeafCurveVCut.LeafModelCurve → LateralTheory.E.E4.LeafPic := by sorry
