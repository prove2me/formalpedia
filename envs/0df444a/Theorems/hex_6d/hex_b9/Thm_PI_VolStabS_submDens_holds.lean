-- Prove2me | Theorems.hex_6d.hex_b9.Thm_PI_VolStabS_submDens_holds
-- name    : PI.VolStabS.submDens_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:35:47.68105+00:00
-- url     : https://prove2.me/theorems/6db984c9-1456-55b6-98eb-0e1072454bed
-- title:
--   Vol Stab S: subm Dens holds
-- statement:
--   The Vol Stab S construction uses the subm Dens holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DensInfTop.lean#L10-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/DensInfTop.lean#L10-L10

import Mathlib
import Definitions.hex_c2.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfCV
import Definitions.hex_7e.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfTop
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

theorem PI.VolStabS.submDens_holds : SubmDens := by sorry
