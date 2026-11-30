-- Prove2me | Theorems.hex_56.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_ConeSheetParam_proof_f2fd37214912
-- name    : P2M_GroundTheory_Heights__Heights_ConeSheetParam_proof_f2fd37214912
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T03:42:46.951392+00:00
-- url     : https://prove2.me/theorems/56e11ce6-e19f-5ece-b38e-874031397a13
-- title:
--   P2 M Ground Theory Heights  Heights Cone Sheet Param proof f2fd37214912: P2 M Ground Theory Heights  Heights Cone Sheet Param proof f2fd37214912
-- statement:
--   The P2 M Ground Theory Heights  Heights Cone Sheet Param proof f2fd37214912 construction uses the P2 M Ground Theory Heights  Heights Cone Sheet Param proof f2fd37214912 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeSheetParam.lean#L71-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeSheetParam.lean#L71-L221

import Mathlib
import Definitions.hex_4b.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeSheetParam
import Definitions.hex_40.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeSheetCover
import Definitions.hex_42.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeProjHyperplaneNull
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_b7.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeSheetParam
import Theorems.hex_78.hex_93.Thm_P2M_GroundTheory_Heights__Heights_ConeIntegralMass_proof_0af09eb068df
import Theorems.hex_98.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mcPts_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix Filter Topology Set
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsGoodProj IsSheet fibre segre mcPts
  IsMultiHomogIdeal mcPts_smul)

theorem P2M_GroundTheory_Heights__Heights_ConeSheetParam_proof_f2fd37214912 (hCov : ConeSheetCover.Statement)
    (hHyp : ConeProjHyperplaneNull.Statement) : ConeSheetParam.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ConeSheetParam».«proof» := P2M_GroundTheory_Heights__Heights_ConeSheetParam_proof_f2fd37214912
