-- Prove2me | Theorems.hex_97.hex_07.Thm_PI_VolStabW_FiniteFieldCounting_sum_exp
-- name    : PI.VolStabW.FiniteFieldCounting.sum_exp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T08:37:31.619297+00:00
-- url     : https://prove2.me/theorems/97071074-5ec5-4a14-bfae-336dfbb9a8dc
-- title:
--   Finite Field Counting: sum exp
-- statement:
--   The Finite Field Counting construction uses the sum exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeilStabilizerVolume/LocDensFFT.lean#L50-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeilStabilizerVolume/LocDensFFT.lean#L50-L63

import Mathlib
import Definitions.hex_cd.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensFFS
import Definitions.hex_51.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensFFT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabW
open PI.VolStabW.FiniteFieldCounting

theorem PI.VolStabW.FiniteFieldCounting.sum_exp (M : ℕ) : ∀ a, a ≤ M →
    ∑ j ∈ Finset.range a, (2 * (M - j) - 1) = 2 * M * a - a ^ 2 := by sorry
