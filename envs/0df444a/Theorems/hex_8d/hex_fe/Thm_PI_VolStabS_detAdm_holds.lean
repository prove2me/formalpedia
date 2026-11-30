-- Prove2me | Theorems.hex_8d.hex_fe.Thm_PI_VolStabS_detAdm_holds
-- name    : PI.VolStabS.detAdm_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:03:10.948534+00:00
-- url     : https://prove2.me/theorems/8dfe855f-431e-5f9d-aff7-62a243aa5214
-- title:
--   Vol Stab S: det Adm holds
-- statement:
--   The Vol Stab S construction uses the det Adm holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DetAdm.lean#L106-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DetAdm.lean#L106-L109

import Mathlib
import Definitions.hex_f7.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdmC
import Definitions.hex_63.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuInvSt
import Definitions.hex_23.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS

theorem PI.VolStabS.detAdm_holds : DetAdm := by sorry
