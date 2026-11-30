-- Prove2me | Theorems.hex_97.hex_85.Thm_PI_StrongApproxE_local_neighbourhood_small
-- name    : PI.StrongApproxE.local_neighbourhood_small
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:21:55.86766+00:00
-- url     : https://prove2.me/theorems/9785e9d4-7c95-4c88-8261-4ab3db934f7b
-- title:
--   Strong Approx E: local neighbourhood small
-- statement:
--   The Strong Approx E construction uses the local neighbourhood small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StrongApproximation/LocalIntegralOfSubstitution.lean#L20-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StrongApproximation/LocalIntegralOfSubstitution.lean#L20-L49

import Mathlib
import Definitions.hex_e2.hex_2d.Def_Formalism_PeriodIntegrals_StrongApproxE
import Definitions.hex_f5.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_LocSmall
import Definitions.hex_1b.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_LocalIntegralOfSubstitution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
open PI PI.StrongApproxE
open Formalism.MainNotions.S.Loc

theorem PI.StrongApproxE.local_neighbourhood_small : LocSmall := by sorry
