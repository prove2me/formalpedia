-- Prove2me | Theorems.hex_be.hex_17.Thm_PI_AprimeInfW_grpDens_of_exp
-- name    : PI.AprimeInfW.grpDens_of_exp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:51:12.018766+00:00
-- url     : https://prove2.me/theorems/be174eb8-a43f-5c9b-bae8-78f52726533e
-- title:
--   Aprime Inf W: grp Dens of exp
-- statement:
--   The Aprime Inf W construction uses the grp Dens of exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/GrpTop.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/GrpTop.lean#L12-L13

import Mathlib
import Definitions.hex_cb.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_BlockEx
import Definitions.hex_ad.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpInj
import Definitions.hex_5e.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceV
import Definitions.hex_d9.hex_56.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_UniInf
import Definitions.hex_78.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpHaarW
import Definitions.hex_1e.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpTop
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

theorem PI.AprimeInfW.grpDens_of_exp (hE : ExpProdU) : GrpDens := by sorry
