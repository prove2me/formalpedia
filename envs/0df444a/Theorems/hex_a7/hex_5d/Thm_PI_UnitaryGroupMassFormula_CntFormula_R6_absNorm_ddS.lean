-- Prove2me | Theorems.hex_a7.hex_5d.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_absNorm_ddS
-- name    : PI.UnitaryGroupMassFormula.CntFormula.R6.absNorm_ddS
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:53:03.676131+00:00
-- url     : https://prove2.me/theorems/a75d0a14-5edc-5504-890d-03f70dbbad8e
-- title:
--   R6: abs Norm dd S
-- statement:
--   The R6 construction uses the abs Norm dd S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/FinrankOFOE.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/FinrankOFOE.lean#L25-L36

import Mathlib
import Definitions.hex_7b.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowers
import Definitions.hex_36.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_FinrankOFOE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.R6.absNorm_ddS (D : Formalism.BasicNotions.D7) :
    FractionalIdeal.absNorm (ddS D) = (((NumberField.discr D.host.F).natAbs : ℚ)) ^ 2 := by sorry
