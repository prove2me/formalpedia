-- Prove2me | Theorems.hex_5e.hex_39.Thm_PI_PrimesDyadicRS_K_small_natural_numbers_bound
-- name    : PI.PrimesDyadicRS.K.small_natural_numbers_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T05:36:28.561855+00:00
-- url     : https://prove2.me/theorems/5e39ee2a-1c45-4df4-a2ab-b48989598b0a
-- title:
--   K: small natural numbers bound
-- statement:
--   The K construction uses the small natural numbers bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicPrimeIntervals/SmallNaturalNumbersBound.lean#L153-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicPrimeIntervals/SmallNaturalNumbersBound.lean#L153-L161

import Mathlib
import Definitions.hex_42.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicPrimeIntervals_ThetaDiff
import Definitions.hex_a4.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicPrimeIntervals_SmallLoop
import Definitions.hex_86.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicPrimeIntervals_Run1
import Definitions.hex_55.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicPrimeIntervals_Run2
import Definitions.hex_06.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicPrimeIntervals_Run3
import Definitions.hex_bd.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicPrimeIntervals_Run4
import Definitions.hex_ca.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicPrimeIntervals_SmallNaturalNumbersBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.PrimesDyadicRS PI.PrimesDyadicRS.K
open Real

theorem PI.PrimesDyadicRS.K.small_natural_numbers_bound : PI.PrimesDyadicRS.W.SmallNat := by sorry
