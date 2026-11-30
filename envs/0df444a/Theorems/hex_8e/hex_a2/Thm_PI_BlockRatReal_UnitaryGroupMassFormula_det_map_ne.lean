-- Prove2me | Theorems.hex_8e.hex_a2.Thm_PI_BlockRatReal_UnitaryGroupMassFormula_det_map_ne
-- name    : PI.BlockRatReal.UnitaryGroupMassFormula.det_map_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T05:25:26.827851+00:00
-- url     : https://prove2.me/theorems/8ea23380-909a-5edc-a69d-6b7aedec6304
-- title:
--   Unitary Group Mass Formula: det map ne
-- statement:
--   The Unitary Group Mass Formula construction uses the det map ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RationalRealBlocks/NuOfAntitone.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RationalRealBlocks/NuOfAntitone.lean#L16-L22

import Mathlib
import Definitions.hex_26.hex_71.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RationalRealBlocks_EvenStep
import Definitions.hex_4c.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RationalRealBlocks_Bridge
import Definitions.hex_9d.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RationalRealBlocks_NuOfAntitone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
noncomputable section
open PI PI.BlockRatReal PI.BlockRatReal.UnitaryGroupMassFormula

theorem PI.BlockRatReal.UnitaryGroupMassFormula.det_map_ne {LL : Type} [Field LL] (embLL : LL →+* ℂ) {k : ℕ} (M0 : GL (Fin k) LL) :
    (M0.1.map embLL).det ≠ 0 := by sorry
