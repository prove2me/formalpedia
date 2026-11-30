-- Prove2me | Theorems.hex_d6.hex_52.Thm_capelli_zero_level
-- name    : capelli_zero_level
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T11:15:09.751825+00:00
-- url     : https://prove2.me/theorems/d6527735-ac15-4f38-901a-b568b00f1492
-- title:
--   capelli zero level: capelli zero level
-- statement:
--   The capelli zero level construction uses the capelli zero level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/QnZeroLevel.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/QnZeroLevel.lean#L5-L6

import Mathlib
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_c8.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ZeroLevelIndex_SecondMinorZeroLevelFormula
import Definitions.hex_4b.hex_26.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnZeroLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem capelli_zero_level : Formalism.FourierDecayAlt.Q.CapLZero ∧ Formalism.FourierDecayAlt.Q.TLZero := by sorry
