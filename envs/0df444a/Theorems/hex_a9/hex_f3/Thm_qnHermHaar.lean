-- Prove2me | Theorems.hex_a9.hex_f3.Thm_qnHermHaar
-- name    : qnHermHaar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T16:57:00.826012+00:00
-- url     : https://prove2.me/theorems/a9f3f19c-01c7-468b-9424-6f860ee3b9e9
-- title:
--   qn Herm Haar: qn Herm Haar
-- statement:
--   The qn Herm Haar construction uses the qn Herm Haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/QnHermHaar.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/QnHermHaar.lean#L14-L18

import Definitions.hex_e3.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_Assemble
import Definitions.hex_0f.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_HermitianAlgebraGeneration
import Definitions.hex_98.hex_84.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnRdSkew
import Definitions.hex_c0.hex_b1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmStar
import Definitions.hex_b8.hex_f1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmMove
import Definitions.hex_e3.hex_1b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnCovDet
import Definitions.hex_46.hex_b7.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnCovHat
import Definitions.hex_6d.hex_ec.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CovariantHatSqOfLin
import Definitions.hex_d5.hex_8b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnCovLin
import Definitions.hex_03.hex_7a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnYLeibniz
import Definitions.hex_9a.hex_81.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnEabGl
import Definitions.hex_a5.hex_83.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnEabPres
import Definitions.hex_69.hex_01.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnHermHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem qnHermHaar : Formalism.FourierDecayAlt.Q.HermHaar := by sorry
