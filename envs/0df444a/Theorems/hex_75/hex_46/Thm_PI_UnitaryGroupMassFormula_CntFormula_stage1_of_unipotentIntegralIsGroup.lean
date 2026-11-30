-- Prove2me | Theorems.hex_75.hex_46.Thm_PI_UnitaryGroupMassFormula_CntFormula_stage1_of_unipotentIntegralIsGroup
-- name    : PI.UnitaryGroupMassFormula.CntFormula.stage1_of_unipotentIntegralIsGroup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:11:28.817312+00:00
-- url     : https://prove2.me/theorems/75464cf0-f49e-5ba5-8753-2e39c6d708ee
-- title:
--   Cnt Formula: stage1 of unipotent Integral Is Group
-- statement:
--   The Cnt Formula construction uses the stage1 of unipotent Integral Is Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/Stage1OfUnipotentIntegralIsGroup.lean#L16-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/Stage1OfUnipotentIntegralIsGroup.lean#L16-L123

import Mathlib
import Definitions.hex_71.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_HTIntLeft
import Definitions.hex_37.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_Stage1OfUnipotentIntegralIsGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.stage1_of_unipotentIntegralIsGroup (hN : UnipotentIntegralIsGroup) : Stage1 := by sorry
