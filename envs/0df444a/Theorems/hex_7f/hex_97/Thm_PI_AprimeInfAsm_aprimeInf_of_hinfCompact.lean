-- Prove2me | Theorems.hex_7f.hex_97.Thm_PI_AprimeInfAsm_aprimeInf_of_hinfCompact
-- name    : PI.AprimeInfAsm.aprimeInf_of_hinfCompact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:04:03.755258+00:00
-- url     : https://prove2.me/theorems/7f97b47d-ac17-541e-a3e8-70b42aed1ba5
-- title:
--   Aprime Inf Asm: aprime Inf of hinf Compact
-- statement:
--   The Aprime Inf Asm construction uses the aprime Inf of hinf Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/AprimeInf.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/AprimeInf.lean#L10-L11

import Mathlib
import Definitions.hex_e3.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_Assembly
import Definitions.hex_40.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayDensExEnd
import Definitions.hex_be.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_NuBridge
import Definitions.hex_c5.hex_db.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AprimeInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.AprimeInfAsm
open PI.AprimeInfW

theorem PI.AprimeInfAsm.aprimeInf_of_hinfCompact (hC : MassDataMassesW.HinfCompact) (hV : GaugeVolUD) : Formalism.L2.SG.Pf.NcReal.AprimeInf := by sorry
