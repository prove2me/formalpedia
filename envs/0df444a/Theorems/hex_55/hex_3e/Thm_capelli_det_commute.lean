-- Prove2me | Theorems.hex_55.hex_3e.Thm_capelli_det_commute
-- name    : capelli_det_commute
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T11:15:12.923013+00:00
-- url     : https://prove2.me/theorems/553edc27-40f7-40ed-b627-33b3b3bfdf78
-- title:
--   capelli det commute: capelli det commute
-- statement:
--   The capelli det commute construction uses the capelli det commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/QmCapComm.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/QmCapComm.lean#L13-L14

import Definitions.hex_9a.hex_81.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnEabGl
import Definitions.hex_a5.hex_83.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnEabPres
import Definitions.hex_9f.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuantumDeterminantCommute_Transfer
import Definitions.hex_28.hex_4d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuantumDeterminantCommute_CapelliOperatorCongruence
import Definitions.hex_ec.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuantumDeterminantCommute_QuantumDeterminantCommutes
import Definitions.hex_69.hex_0c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmCapComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem capelli_det_commute : Formalism.FourierDecayAlt.Q.CapCommute := by sorry
