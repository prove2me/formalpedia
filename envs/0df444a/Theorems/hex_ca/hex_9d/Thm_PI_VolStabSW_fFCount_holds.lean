-- Prove2me | Theorems.hex_ca.hex_9d.Thm_PI_VolStabSW_fFCount_holds
-- name    : PI.VolStabSW.fFCount_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:41:56.514832+00:00
-- url     : https://prove2.me/theorems/ca9d8eef-9238-4b3d-a709-4ced4efa0044
-- title:
--   Vol Stab SW: f FCount holds
-- statement:
--   The Vol Stab SW construction uses the f FCount holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocDensFFAll.lean#L7-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocDensFFAll.lean#L7-L7

import Mathlib
import Definitions.hex_c4.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensFFT
import Definitions.hex_08.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensFFIn
import Definitions.hex_1e.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensFFAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolStabSW

theorem PI.VolStabSW.fFCount_holds : FFCount := by sorry
