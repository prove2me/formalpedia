-- Prove2me | Theorems.hex_71.hex_ac.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hT_f_xc
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hT_f_xc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:35:24.370307+00:00
-- url     : https://prove2.me/theorems/71ac328c-4333-5e37-8048-d734adf787ef
-- title:
--   Rows Mass W: h T f xc
-- statement:
--   The Rows Mass W construction uses the h T f xc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L83-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L83-L86

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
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
variable {f : Fin D.R.rS → (VS D).V}

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hT_f_xc (hf : IsDualF F0 f) (a : Fin D.R.rS) (v : (VS D).V) :
    (VS D).hT (f a) (xcL F0 f v) = (VS D).hT (f a) v := by sorry
