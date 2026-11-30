-- Prove2me | Theorems.hex_b1.hex_00.Thm_PI_VolStabS_FFHS_ffH_isHS
-- name    : PI.VolStabS.FFHS.ffH_isHS
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T08:37:02.204254+00:00
-- url     : https://prove2.me/theorems/b100b1c4-422d-53d4-ba3c-5a6ee5875cde
-- title:
--   FFHS: ff H is HS
-- statement:
--   The FFHS construction uses the ff H is HS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensFFIn.lean#L24-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensFFIn.lean#L24-L45

import Mathlib
import Definitions.hex_51.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensFFCnt
import Definitions.hex_0a.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensFFIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS PI.VolStabS.FFHS
open Module Polynomial
variable {K : Type} [Field K] {σ : K →+* K}

theorem PI.VolStabS.FFHS.ffH_isHS (hσ : ∀ x, σ (σ x) = x) {M : ℕ} (J : Matrix (Fin M) (Fin M) K)
    (hJ : ∀ i j, σ (J j i) = J i j) (hdet : IsUnit J.det) : IsHS σ (ffH σ J) := by sorry
