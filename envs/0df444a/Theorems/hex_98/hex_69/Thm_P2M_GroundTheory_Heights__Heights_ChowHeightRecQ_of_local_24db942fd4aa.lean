-- Prove2me | Theorems.hex_98.hex_69.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_of_local_24db942fd4aa
-- name    : P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_of_local_24db942fd4aa
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:44:40.126897+00:00
-- url     : https://prove2.me/theorems/986939d1-6bf9-46c6-80a9-1a35f36fc5c6
-- title:
--   P2 M Ground Theory Heights  Heights Chow Height Rec Q of local 24db942fd4aa: P2 M Ground Theory Heights  Heights Chow Height Rec Q of local 24db942fd4aa
-- statement:
--   The P2 M Ground Theory Heights  Heights Chow Height Rec Q of local 24db942fd4aa construction uses the P2 M Ground Theory Heights  Heights Chow Height Rec Q of local 24db942fd4aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PChowHeightRecQ.lean#L292-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PChowHeightRecQ.lean#L292-L305

import Mathlib
import Definitions.hex_0c.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecQOfRecursion
import Definitions.hex_90.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecursion
import Definitions.hex_f1.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ContinuousHermNormGroup
import Definitions.hex_fa.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PBaseChangeAvoid
import Definitions.hex_3e.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_Imports
import Definitions.hex_44.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PChowHeightRecQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.ChowHeightRecQ
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsHorizontal divSupp multAt geoNum charOf arInt)
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_of_local_24db942fd4aa (hSV : ChowFormSectionVertical.Statement) (hA : MahlerSection.Statement)
    (hB : ChowFormBaseChange.Statement) (hAv : BaseChangeAvoid.Statement) (hSec : ChowFormSection.Statement)
    (hV : ObjectsChow.VertPartEq.Statement) (hC : ComplexFibreCycle.Statement)
    (hI : ConeIntegralPts.Statement) : ChowHeightRecQ.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowHeightRecQ».«of_local» := P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_of_local_24db942fd4aa
