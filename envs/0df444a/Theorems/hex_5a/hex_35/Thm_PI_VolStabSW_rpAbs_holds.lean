-- Prove2me | Theorems.hex_5a.hex_35.Thm_PI_VolStabSW_rpAbs_holds
-- name    : PI.VolStabSW.rpAbs_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:02:59.807105+00:00
-- url     : https://prove2.me/theorems/5a35f245-bff8-4666-8196-2a2561fd86a8
-- title:
--   Vol Stab SW: rp Abs holds
-- statement:
--   The Vol Stab SW construction uses the rp Abs holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/RpAbsHolds.lean#L11-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/RpAbsHolds.lean#L11-L121

import Mathlib
import Definitions.hex_f7.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_KapIntegral
import Definitions.hex_a0.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_RpAbsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open MeasureTheory Filter Finset PI.VolStabSW.RPA
open scoped NNReal ENNReal

theorem PI.VolStabSW.rpAbs_holds : RPAbs := by sorry
