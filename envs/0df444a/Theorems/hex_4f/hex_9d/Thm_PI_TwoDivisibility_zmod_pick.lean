-- Prove2me | Theorems.hex_4f.hex_9d.Thm_PI_TwoDivisibility_zmod_pick
-- name    : PI.TwoDivisibility.zmod_pick
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T08:29:33.803399+00:00
-- url     : https://prove2.me/theorems/4f9d6256-1419-5d1b-b2fa-4431f9cf93b7
-- title:
--   Two Divisibility: zmod pick
-- statement:
--   The Two Divisibility construction uses the zmod pick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegerCoordinatesZero/IntCoordsZero.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegerCoordinatesZero/IntCoordsZero.lean#L27-L30

import Mathlib
import Definitions.hex_01.hex_67.Def_Formalism_PeriodIntegrals_KerLat
import Definitions.hex_ae.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerCoordinatesZero_IntCoordsZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.TwoDivisibility

theorem PI.TwoDivisibility.zmod_pick : ∀ a b c e : ZMod 2, a + e = 1 → b * c = 0 →
    ∃ m n : ZMod 2, (m * a + n * c ≠ 0 ∨ m * b + n * e ≠ 0) ∧
      (m - (m * a + n * c) ≠ 0 ∨ n - (m * b + n * e) ≠ 0) := by sorry
