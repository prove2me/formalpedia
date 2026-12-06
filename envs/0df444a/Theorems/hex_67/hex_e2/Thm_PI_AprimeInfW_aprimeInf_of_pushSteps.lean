-- Prove2me | Theorems.hex_67.hex_e2.Thm_PI_AprimeInfW_aprimeInf_of_pushSteps
-- name    : PI.AprimeInfW.aprimeInf_of_pushSteps
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:28:42.156464+00:00
-- url     : https://prove2.me/theorems/67e25f5d-eba1-5cc7-81bd-7c9d8a7e48ce
-- title:
--   Aprime Inf W: aprime Inf of push Steps
-- statement:
--   The Aprime Inf W construction uses the aprime Inf of push Steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PushTop.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PushTop.lean#L13-L15

import Mathlib
import Definitions.hex_5f.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_DetNZHolds
import Definitions.hex_e7.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SdTestC
import Definitions.hex_cf.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_AprimeInfOfLeaves
import Definitions.hex_30.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW

theorem PI.AprimeInfW.aprimeInf_of_pushSteps (hE : ExInf) (hL : PushLFin) (hU : OrbUniq) (hC : ConstTest)
    (hW : WeilInf) (hH : HtotInf) (hG : GinfTest) : Formalism.L2.SG.Pf.NcReal.AprimeInf := by sorry
