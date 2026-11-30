-- Prove2me | Theorems.hex_51.hex_81.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hT_xc_yc
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hT_xc_yc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:54:59.422244+00:00
-- url     : https://prove2.me/theorems/518125bd-f67a-5035-ba95-30389d2f71ef
-- title:
--   Rows Mass W: h T xc yc
-- statement:
--   The Rows Mass W construction uses the h T xc yc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/HermFormShiftedVectorZero.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/HermFormShiftedVectorZero.lean#L41-L46

import Mathlib
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
import Definitions.hex_f5.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_HermFormShiftedVectorZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0}

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hT_xc_yc (g : Fin D.R.rS → (VS D).V) (l w : (VS D).V) :
    (VS D).hT l (xcL F0 g w) = (VS D).hT (ycL F0 g l) w := by sorry
