-- Prove2me | Theorems.hex_6f.hex_d7.Thm_Formalism_MainNotions_RT_PeriodPointConditions_conditional_of_point_period
-- name    : Formalism.MainNotions.RT.PeriodPointConditions.conditional_of_point_period
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T11:16:43.120985+00:00
-- url     : https://prove2.me/theorems/6fd7b554-8b07-59be-9ee7-8c4438fde3da
-- title:
--   Period Point Conditions: conditional of point period
-- statement:
--   The Period Point Conditions construction uses the conditional of point period property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/StatementFT/PeriodPointConditions.lean#L66-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/StatementFT/PeriodPointConditions.lean#L66-L67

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

theorem Formalism.MainNotions.RT.PeriodPointConditions.conditional_of_point_period {D : D7} {Dx : DivX D} {T : TwForms D} (h : aPairAt D Dx T) : PointPeriodConditional D Dx T := by sorry
