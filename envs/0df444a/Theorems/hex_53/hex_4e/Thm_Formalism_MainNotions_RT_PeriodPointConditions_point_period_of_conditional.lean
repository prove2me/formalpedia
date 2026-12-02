-- Prove2me | Theorems.hex_53.hex_4e.Thm_Formalism_MainNotions_RT_PeriodPointConditions_point_period_of_conditional
-- name    : Formalism.MainNotions.RT.PeriodPointConditions.point_period_of_conditional
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T11:16:26.849159+00:00
-- url     : https://prove2.me/theorems/534e024d-b55e-5d25-b72c-23037b293f0b
-- title:
--   Period Point Conditions: point period of conditional
-- statement:
--   The Period Point Conditions construction uses the point period of conditional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/StatementFT/PeriodPointConditions.lean#L63-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/StatementFT/PeriodPointConditions.lean#L63-L64

import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
import Definitions.hex_74.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_BothSym
import Definitions.hex_fc.hex_69.Def_Formalism_SharpRestriction_Divisibility_StatementFT_PeriodPointConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RT Formalism.MainNotions.RT.PeriodPointConditions
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions
attribute [local instance] MemberForms.clsPFin

theorem Formalism.MainNotions.RT.PeriodPointConditions.point_period_of_conditional {D : D7} {Dx : DivX D} {T : TwForms D} (h : PointPeriodConditional D Dx T) (t : PeriodTwistCompatibility D Dx T) :
    aPairAt D Dx T := by sorry
