-- Prove2me | Theorems.hex_b6.hex_88.Thm_PI_StrongApproxE_strong_approximation_finite_places
-- name    : PI.StrongApproxE.strong_approximation_finite_places
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T13:47:43.723794+00:00
-- url     : https://prove2.me/theorems/b688f305-4582-5772-9482-2f6ab6bb67c6
-- title:
--   Strong Approx E: strong approximation finite places
-- statement:
--   The Strong Approx E construction uses the strong approximation finite places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StrongApproximation/DedekindLFunctions.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StrongApproximation/DedekindLFunctions.lean#L31-L33

import Mathlib
import Definitions.hex_e2.hex_2d.Def_Formalism_PeriodIntegrals_StrongApproxE
import Definitions.hex_f5.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_LocSmall
import Definitions.hex_66.hex_88.Def_Lemmata_Cancellation_EnnrealVolumeRatioStepCancel
import Definitions.hex_98.hex_0c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_DedekindLFunctions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField
open PI PI.StrongApproxE

theorem PI.StrongApproxE.strong_approximation_finite_places : DedSA := by sorry
