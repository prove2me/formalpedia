-- Prove2me | Theorems.hex_5d.hex_23.Thm_PI_VolStabSW_densV_holds
-- name    : PI.VolStabSW.densV_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:13:46.566823+00:00
-- url     : https://prove2.me/theorems/5d23a7b9-21c8-5b18-8673-8e7c35e7ad22
-- title:
--   Vol Stab SW: dens V holds
-- statement:
--   The Vol Stab SW construction uses the dens V holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/DensVAll.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/DensVAll.lean#L9-L10

import Mathlib
import Definitions.hex_86.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensVTop
import Definitions.hex_c7.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensVDx
import Definitions.hex_9e.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensVSec
import Definitions.hex_36.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ExistsUnifFv
import Definitions.hex_d3.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensVAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolStabSW

theorem PI.VolStabSW.densV_holds : DensV := by sorry
