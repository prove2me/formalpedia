-- Prove2me | Theorems.hex_5c.hex_9a.Thm_Formalism_MainNotions_S_Inh_gap_scale_numeric_setting_pos
-- name    : Formalism.MainNotions.S.Inh.gap_scale_numeric_setting_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:45:47.217131+00:00
-- url     : https://prove2.me/theorems/5c9af18c-b7bc-4405-b711-f4580eac2168
-- title:
--   Inh: gap scale numeric setting pos
-- statement:
--   The Inh construction uses the gap scale numeric setting pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/NumericSettingWithGapSatisfiable.lean#L320-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/NumericSettingWithGapSatisfiable.lean#L320-L322

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix Formalism.QuantumDeterminants Formalism.QuantumDeterminants.GBasic
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem Formalism.MainNotions.S.Inh.gap_scale_numeric_setting_pos (k r : ℕ) (C : ℝ) : (0 : ℝ) < (gapScaleForNumericSetting k r C : ℝ) := by sorry
