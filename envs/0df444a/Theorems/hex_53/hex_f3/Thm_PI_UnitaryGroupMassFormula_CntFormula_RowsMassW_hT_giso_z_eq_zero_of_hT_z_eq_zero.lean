-- Prove2me | Theorems.hex_53.hex_f3.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hT_giso_z_eq_zero_of_hT_z_eq_zero
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hT_giso_z_eq_zero_of_hT_z_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:54:52.090072+00:00
-- url     : https://prove2.me/theorems/53f3d93a-5dd5-5156-ac0a-6ae9a3a4cb11
-- title:
--   Rows Mass W: h T giso z eq zero of h T z eq zero
-- statement:
--   The Rows Mass W construction uses the h T giso z eq zero of h T z eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/HermFormShiftedVectorZero.lean#L122-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/HermFormShiftedVectorZero.lean#L122-L125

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
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hT_giso_z_eq_zero_of_hT_z_eq_zero {g : Fin D.R.rS → (VS D).V} (hz : ∀ b, (VS D).hT (g b) F0.z = 0) (t : D.host.E) (b : Fin D.R.rS) :
    (VS D).hT (giso F0 g t b) F0.z = 0 := by sorry
