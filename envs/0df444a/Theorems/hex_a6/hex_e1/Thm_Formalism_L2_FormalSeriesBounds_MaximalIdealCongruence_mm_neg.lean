-- Prove2me | Theorems.hex_a6.hex_e1.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_neg
-- name    : Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.mm_neg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T09:58:27.089055+00:00
-- url     : https://prove2.me/theorems/a6e1f85d-0d41-565f-ac0a-7b26d8c6fdc5
-- title:
--   Maximal Ideal Congruence: mm neg
-- statement:
--   The Maximal Ideal Congruence construction uses the mm neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/MaximalOfValuationGeOne.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/MaximalOfValuationGeOne.lean#L19-L22

import Definitions.hex_f7.hex_26.Def_Formalism_LocalToGlobal_CharacterGerms_FirstStepSecondHalfCondition
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval
variable {C : Type} [Field C] {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.mm_neg {a : C} (h : V.MM a) : V.MM (-a) := by sorry
