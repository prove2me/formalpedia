-- Prove2me | Theorems.hex_80.hex_87.Thm_PI_CntNotPosW_notPosAll
-- name    : PI.CntNotPosW.notPosAll
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:39:12.663809+00:00
-- url     : https://prove2.me/theorems/8087b827-bbdf-4e78-84e6-129224abbadc
-- title:
--   Cnt Not Pos W: not Pos All
-- statement:
--   The Cnt Not Pos W construction uses the not Pos All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/TotPosOfFlags.lean#L24-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/TotPosOfFlags.lean#L24-L39

import Mathlib
import Definitions.hex_72.hex_ff.Def_Formalism_PeriodIntegrals_CntLocalParts
import Definitions.hex_fb.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_LeadingMinorFullEqProd
import Definitions.hex_c5.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_TotPosOfFlags
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotPosW
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.CntNotPosW.notPosAll : PI.CntLocalParts.NotPosAll := by sorry
