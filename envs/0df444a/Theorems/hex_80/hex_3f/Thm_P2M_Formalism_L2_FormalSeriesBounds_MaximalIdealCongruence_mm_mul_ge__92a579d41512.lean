-- Prove2me | Theorems.hex_80.hex_3f.Thm_P2M_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_mul_ge__92a579d41512
-- name    : P2M_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_mul_ge__92a579d41512
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T09:58:33.03453+00:00
-- url     : https://prove2.me/theorems/803f086c-1070-54c6-a0f0-2faca3451fd9
-- title:
--   P2 M Formalism L2 Formal Series Bounds Maximal Ideal Congruence mm mul ge  92a579d41512: P2 M Formalism L2 Formal Series Bounds Maximal Ideal Congruence mm mul ge  92a579d41512
-- statement:
--   The P2 M Formalism L2 Formal Series Bounds Maximal Ideal Congruence mm mul ge  92a579d41512 construction uses the P2 M Formalism L2 Formal Series Bounds Maximal Ideal Congruence mm mul ge  92a579d41512 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/MaximalOfValuationGeOne.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/MaximalOfValuationGeOne.lean#L28-L30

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

theorem P2M_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_mul_ge__92a579d41512 {a b : C} (ha : V.Ge 0 a) (hb : V.MM b) : V.MM (a * b) := by sorry

alias «Formalism».«L2».«FormalSeriesBounds».«MaximalIdealCongruence».«mm_mul_ge'» := P2M_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_mul_ge__92a579d41512
