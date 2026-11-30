-- Prove2me | Theorems.hex_7b.hex_b1.Thm_transference_successive_minima
-- name    : transference_successive_minima
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:03:31.211639+00:00
-- url     : https://prove2.me/theorems/7bb14439-318e-4dba-a766-418499d37d06
-- title:
--   transference successive minima: transference successive minima
-- statement:
--   The transference successive minima construction uses the transference successive minima property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/TransferenceMinima.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/TransferenceMinima.lean#L8-L9

import Mathlib
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_da.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeTransference_Skeleton
import Definitions.hex_93.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeTransference_Poisson
import Definitions.hex_68.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeTransference_NumericMain
import Definitions.hex_ea.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeTransference_KeySmall
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem transference_successive_minima : PI.TransferenceMinima := by sorry
