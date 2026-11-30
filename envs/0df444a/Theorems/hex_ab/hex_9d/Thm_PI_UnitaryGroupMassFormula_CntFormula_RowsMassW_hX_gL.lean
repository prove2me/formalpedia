-- Prove2me | Theorems.hex_ab.hex_9d.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hX_gL
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hX_gL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:54:59.227773+00:00
-- url     : https://prove2.me/theorems/ab9da60e-3cce-5398-919e-febc5035c589
-- title:
--   Rows Mass W: h X g L
-- statement:
--   The Rows Mass W construction uses the h X g L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L251-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L251-L254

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

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hX_gL {x : (VS D).V} (hx : x ∈ F0.X) (w : (VS D).V) :
    (VS D).hT x (gL σ hf hf' w) = (VS D).hT x w := by sorry
