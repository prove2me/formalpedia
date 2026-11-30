-- Prove2me | Theorems.hex_5a.hex_4d.Thm_Formalism_MainNotions_S_Inh_numeric_setting_with_gap_satisfiable
-- name    : Formalism.MainNotions.S.Inh.numeric_setting_with_gap_satisfiable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:08:41.675234+00:00
-- url     : https://prove2.me/theorems/5a4d10df-0cba-5c87-b6da-31f5d98cbd6b
-- title:
--   Inh: numeric setting with gap satisfiable
-- statement:
--   The Inh construction uses the numeric setting with gap satisfiable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/NumericSettingWithGapSatisfiable.lean#L326-L412
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/NumericSettingWithGapSatisfiable.lean#L326-L412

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
open Formalism.MainNotions.CayleySignature

theorem Formalism.MainNotions.S.Inh.numeric_setting_with_gap_satisfiable (k r : ℕ) (hk : 1 ≤ k) (he : Even k) (C : ℝ) :
    ∃ z c u v b, RealPlaceNumericalSetting k r z c u v b ∧ GapC C k r b := by sorry
