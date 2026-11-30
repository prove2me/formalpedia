-- Prove2me | Theorems.hex_a0.hex_19.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_gL_sub_yc
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.gL_sub_yc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:54:55.922499+00:00
-- url     : https://prove2.me/theorems/a019f7ad-6527-5267-b39c-1bab0f661659
-- title:
--   Rows Mass W: g L sub yc
-- statement:
--   The Rows Mass W construction uses the g L sub yc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L243-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L243-L245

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
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}
variable {f f' : Fin D.R.rS → (VS D).V}
variable (σ : WbQ D F0 →ₗ[D.host.E] WbQ D F0) (hf : IsDualF F0 f) (hf' : IsDualF F0 f')

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.gL_sub_yc (v : (VS D).V) :
    gL σ hf hf' v - ycL F0 f' (gL σ hf hf' v) = xcL F0 f (v - ycL F0 f v) + iotaL hf' (σ (pL hf v)) := by sorry
