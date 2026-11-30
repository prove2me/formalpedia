-- Prove2me | Theorems.hex_a1.hex_d8.Thm_PI_VolStabSW_FiniteFieldCounting_swapR_apply
-- name    : PI.VolStabSW.FiniteFieldCounting.swapR_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:06:36.209838+00:00
-- url     : https://prove2.me/theorems/a1d89429-61b6-49fd-bd6f-06c687f6c245
-- title:
--   Finite Field Counting: swap R apply
-- statement:
--   The Finite Field Counting construction uses the swap R apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocDensFFT.lean#L124-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocDensFFT.lean#L124-L124

import Mathlib
import Definitions.hex_f1.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensFFS
import Definitions.hex_c4.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensFFT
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
open PI.VolStabSW.FiniteFieldCounting

theorem PI.VolStabSW.FiniteFieldCounting.swapR_apply (k : Type) [Field k] (y : k × k) : FiniteFieldSplitting.swapR k y = y.swap := by sorry
