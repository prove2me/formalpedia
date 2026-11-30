-- Prove2me | Theorems.hex_a0.hex_77.Thm_PI_VolStabS_FiniteFieldCounting_split_delta
-- name    : PI.VolStabS.FiniteFieldCounting.split_delta
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T08:36:37.319563+00:00
-- url     : https://prove2.me/theorems/a077a6dc-a99c-44bb-a8b8-557a4aa0b057
-- title:
--   Finite Field Counting: split delta
-- statement:
--   The Finite Field Counting construction uses the split delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensFFT.lean#L110-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensFFT.lean#L110-L120

import Mathlib
import Definitions.hex_08.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensFFS
import Definitions.hex_e6.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensFFT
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
open PI.VolStabS.FiniteFieldCounting

theorem PI.VolStabS.FiniteFieldCounting.split_delta (M a : ℕ) (ha : a + 2 ≤ M) (q : ℝ) (hq : 1 ≤ q) (i : Fin a) :
    |-(q ^ (i : ℕ) / q ^ M)| ≤ (q⁻¹) ^ 2 := by sorry
