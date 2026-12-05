-- Prove2me | Theorems.hex_d2.hex_1b.Thm_PI_AprimeInfW_fibOrbAt_of_compact
-- name    : PI.AprimeInfW.fibOrbAt_of_compact
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:58:35.582481+00:00
-- url     : https://prove2.me/theorems/d21b75ab-1fc6-5382-8604-b29c1808037e
-- title:
--   Aprime Inf W: fib Orb At of compact
-- statement:
--   The Aprime Inf W construction uses the fib Orb At of compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/FibNear.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/FibNear.lean#L11-L12

import Mathlib
import Definitions.hex_c4.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_UnitsOpenTens
import Definitions.hex_cb.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstTestOfPolarWh
import Definitions.hex_3d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_FibOrbP
import Definitions.hex_b7.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_FibAllP
import Definitions.hex_10.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_FibNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.AprimeInfW

theorem PI.AprimeInfW.fibOrbAt_of_compact (hC : MassDataMassesW.HinfCompact) : FibOrbAt := by sorry
