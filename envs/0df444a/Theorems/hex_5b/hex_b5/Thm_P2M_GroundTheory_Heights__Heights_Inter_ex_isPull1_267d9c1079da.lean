-- Prove2me | Theorems.hex_5b.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_Inter_ex_isPull1_267d9c1079da
-- name    : P2M_GroundTheory_Heights__Heights_Inter_ex_isPull1_267d9c1079da
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T03:33:32.85678+00:00
-- url     : https://prove2.me/theorems/5bb5453f-4625-5122-b8a0-5b4759c61c25
-- title:
--   P2 M Ground Theory Heights  Heights Inter ex is Pull1 267d9c1079da: P2 M Ground Theory Heights  Heights Inter ex is Pull1 267d9c1079da
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter ex is Pull1 267d9c1079da construction uses the P2 M Ground Theory Heights  Heights Inter ex is Pull1 267d9c1079da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/StatementsAntisym.lean#L791-L800
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/StatementsAntisym.lean#L791-L800

import Mathlib
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial Matrix ComplexOrder ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
attribute [instance] ProjectiveLineBundle.fieldΩ ProjectiveLineBundle.finι ProjectiveLineBundle.finν ProjectiveLineBundle.finκ ProjectiveLineBundle.acgE ProjectiveLineBundle.modE
  ProjectiveLineBundle.fieldΦ ProjectiveLineBundle.algΦ

theorem P2M_GroundTheory_Heights__Heights_Inter_ex_isPull1_267d9c1079da (c : T.YBlk → ℤ) :
    IsPullHerm (diagonalBlockIndex 1) (T.yyEmb 1) (HermLine.ofMetrics (fun k => fsMetric (ExY k)) c) (exPull 1 c) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«ex_isPull1» := P2M_GroundTheory_Heights__Heights_Inter_ex_isPull1_267d9c1079da
