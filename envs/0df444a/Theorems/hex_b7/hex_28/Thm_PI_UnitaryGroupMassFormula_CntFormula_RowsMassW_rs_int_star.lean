-- Prove2me | Theorems.hex_b7.hex_28.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rs_int_star
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.rs_int_star
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:29:02.433055+00:00
-- url     : https://prove2.me/theorems/b728c1fe-755a-5826-afff-ce9e585cf812
-- title:
--   Rows Mass W: rs int star
-- statement:
--   The Rows Mass W construction uses the rs int star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/LatticeUnimodular.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/LatticeUnimodular.lean#L53-L56

import Mathlib
import Definitions.hex_76.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LatticeFlagExists
import Definitions.hex_87.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CoordLInjective
import Definitions.hex_aa.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LatticeUnimodular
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

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.rs_int_star {x : D.host.E} (hx : ∃ o : 𝓞 D.host.E, (o : D.host.E) = x) :
    ∃ o : 𝓞 D.host.E, (o : D.host.E) = star x := by sorry
