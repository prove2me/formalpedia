-- Prove2me | Theorems.hex_8d.hex_ad.Thm_GroundTheory_Global_vcPoint_constPoint
-- name    : GroundTheory.Global.vcPoint_constPoint
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:58:55.389401+00:00
-- url     : https://prove2.me/theorems/8dad9ea5-bc1f-5a28-b4e3-8efeb45292f1
-- title:
--   Global: vc Point const Point
-- statement:
--   The Global construction uses the vc Point const Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DegreeOneAutomorphismPoints.lean#L38-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DegreeOneAutomorphismPoints.lean#L38-L48

import Mathlib
import Definitions.hex_c4.hex_fb.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphism
import Definitions.hex_7e.hex_a7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SupersingularPowField
import Definitions.hex_24.hex_e1.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismPoints
import Theorems.hex_85.hex_1b.Thm_GroundTheory_Global_IsShortForm_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open WeierstrassCurve WeierstrassCurve.Affine GroundTheory.Arith.Abelian
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {A B : WeierstrassCurve F}
  [A.IsElliptic] [B.IsElliptic]
omit [IsAlgClosed F] [A.IsElliptic] [B.IsElliptic]

theorem GroundTheory.Global.vcPoint_constPoint (C : VariableChange F) (hC : C • A = B) (R : A.toAffine.Point) :
    vcPoint (C.baseChange A.toAffine.FunctionField) (Elliptic.baseChange_smul_eq C _ hC)
        (constPoint A R) = constMap B A.toAffine.FunctionField (vcPoint C hC R) := by sorry
