-- Prove2me | Theorems.hex_76.hex_eb.Thm_GlobalTheory_LinRed_Model_isLinRed_units
-- name    : GlobalTheory.LinRed.Model.isLinRed_units
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:46:18.874867+00:00
-- url     : https://prove2.me/theorems/76ebab86-2b0b-5b79-8687-f00b660263fb
-- title:
--   Model: is Lin Red units
-- statement:
--   The Model construction uses the is Lin Red units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/FiniteDimensionalOfTrivialIsAdmOn.lean#L13-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/FiniteDimensionalOfTrivialIsAdmOn.lean#L13-L47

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

theorem GlobalTheory.LinRed.Model.isLinRed_units (n : ℕ) : IsLinRed {g : Matrix (Fin n) (Fin n) ℂ | IsUnit g} := by sorry
