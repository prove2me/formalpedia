-- Prove2me | Theorems.hex_7a.hex_66.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_apply_z_eq_z_of_mem_stabF
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.apply_z_eq_z_of_mem_stabF
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:06:10.993456+00:00
-- url     : https://prove2.me/theorems/7a66b5db-34ca-562c-93f7-7c66a87e52a3
-- title:
--   Rows Mass W: apply z eq z of mem stab F
-- statement:
--   The Rows Mass W construction uses the apply z eq z of mem stab F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/StabFSymmMemPerp.lean#L33-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/StabFSymmMemPerp.lean#L33-L33

import Mathlib
import Definitions.hex_84.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ZMemPerp
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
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
variable (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {D F0}

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.apply_z_eq_z_of_mem_stabF {γ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hγ : γ ∈ stabF D F0) : γ F0.z = F0.z := by sorry
