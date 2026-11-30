-- Prove2me | Theorems.hex_58.hex_4f.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_gL_perpf
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.gL_perpf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:35:28.390793+00:00
-- url     : https://prove2.me/theorems/584ff7fe-bc59-5421-ad68-4cf22b716e92
-- title:
--   Rows Mass W: g L perpf
-- statement:
--   The Rows Mass W construction uses the g L perpf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L284-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L284-L293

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

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.gL_perpf {u : (VS D).V} (hue : ∀ a, (VS D).hT (F0.e a) u = 0) (huf : ∀ a, (VS D).hT (f a) u = 0) :
    gL σ hf hf' u = iotaL hf' (σ (Submodule.Quotient.mk ⟨u, mem_perp_of F0 hue⟩)) := by sorry
