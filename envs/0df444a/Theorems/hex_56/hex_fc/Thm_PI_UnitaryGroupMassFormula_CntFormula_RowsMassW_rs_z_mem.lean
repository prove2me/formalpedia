-- Prove2me | Theorems.hex_56.hex_fc.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rs_z_mem
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.rs_z_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:55:37.050211+00:00
-- url     : https://prove2.me/theorems/56fcf0c3-7665-5dfe-a5e7-29d464f76e8c
-- title:
--   Rows Mass W: rs z mem
-- statement:
--   The Rows Mass W construction uses the rs z mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/LatticeFlagExists.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/LatticeFlagExists.lean#L44-L49

import Mathlib
import Definitions.hex_c9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RsMemPerpIff
import Definitions.hex_76.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LatticeFlagExists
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
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {f : Fin D.R.rS → (VS D).V}
  {M : Submodule (𝓞 D.host.E) (WbQ D F0)}

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.rs_z_mem (hf : PartnerOK D F0 f) (hM : IsGlueLat (hWb D F0) (zbar D F0) M) :
    F0.z ∈ lamC D F0 f M := by sorry
