-- Prove2me | Theorems.hex_d2.hex_78.Thm_PI_AprimeInfW_properOrb_of_compact
-- name    : PI.AprimeInfW.properOrb_of_compact
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:57:46.241938+00:00
-- url     : https://prove2.me/theorems/d278383f-c11d-5f98-b916-0edcbb69372f
-- title:
--   Aprime Inf W: proper Orb of compact
-- statement:
--   The Aprime Inf W construction uses the proper Orb of compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/ConstFin.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/ConstFin.lean#L9-L10

import Mathlib
import Definitions.hex_cb.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstTestOfPolarWh
import Definitions.hex_0e.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_WittInfHolds
import Definitions.hex_e1.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstFin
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

theorem PI.AprimeInfW.properOrb_of_compact (hH : MassDataMassesW.HinfCompact) : ProperOrb := by sorry
