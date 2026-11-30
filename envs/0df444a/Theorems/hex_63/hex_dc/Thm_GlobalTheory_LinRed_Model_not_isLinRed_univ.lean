-- Prove2me | Theorems.hex_63.hex_dc.Thm_GlobalTheory_LinRed_Model_not_isLinRed_univ
-- name    : GlobalTheory.LinRed.Model.not_isLinRed_univ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:46:12.199659+00:00
-- url     : https://prove2.me/theorems/63dc3c20-406b-5b37-897b-75eb06859393
-- title:
--   Model: not is Lin Red univ
-- statement:
--   The Model construction uses the not is Lin Red univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/FiniteDimensionalOfTrivialIsAdmOn.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/FiniteDimensionalOfTrivialIsAdmOn.lean#L49-L50

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_99.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_FiniteDimensionalOfTrivialIsAdmOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.LinRed GlobalTheory.LinRed.Model
variable {n : ℕ}

theorem GlobalTheory.LinRed.Model.not_isLinRed_univ : ¬ IsLinRed (Set.univ : Set (Matrix (Fin 1) (Fin 1) ℂ)) := by sorry
