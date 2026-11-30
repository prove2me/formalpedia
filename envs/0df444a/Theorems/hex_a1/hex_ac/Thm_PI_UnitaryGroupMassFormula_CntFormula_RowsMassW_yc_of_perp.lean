-- Prove2me | Theorems.hex_a1.hex_ac.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_yc_of_perp
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.yc_of_perp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:35:05.827123+00:00
-- url     : https://prove2.me/theorems/a1acbf6f-2736-5d32-a400-c51a3fadf94d
-- title:
--   Rows Mass W: yc of perp
-- statement:
--   The Rows Mass W construction uses the yc of perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L120-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L120-L122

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

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.yc_of_perp {u : (VS D).V} (hu : u ∈ perpS (VS D) F0.X) : ycL F0 f u = 0 := by sorry
