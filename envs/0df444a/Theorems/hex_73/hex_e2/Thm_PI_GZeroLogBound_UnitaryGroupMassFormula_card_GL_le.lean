-- Prove2me | Theorems.hex_73.hex_e2.Thm_PI_GZeroLogBound_UnitaryGroupMassFormula_card_GL_le
-- name    : PI.GZeroLogBound.UnitaryGroupMassFormula.card_GL_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:22:42.981581+00:00
-- url     : https://prove2.me/theorems/73e27038-973f-46f4-8b14-7e24b1dc36ca
-- title:
--   Unitary Group Mass Formula: card GL le
-- statement:
--   The Unitary Group Mass Formula construction uses the card GL le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GeneralLinearCardBound/ZeroLogBound.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GeneralLinearCardBound/ZeroLogBound.lean#L10-L17

import Mathlib
import Definitions.hex_ef.hex_c8.Def_Formalism_PeriodIntegrals_GZeroLogBound
import Definitions.hex_4e.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GeneralLinearCardBound_ZeroLogBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GZeroLogBound PI.GZeroLogBound.UnitaryGroupMassFormula
open Formalism.BasicNotions

theorem PI.GZeroLogBound.UnitaryGroupMassFormula.card_GL_le (r g : ℕ) [NeZero g] :
    Nat.card (GL (Fin r) (ZMod g)) ≤ g ^ (r * r) := by sorry
