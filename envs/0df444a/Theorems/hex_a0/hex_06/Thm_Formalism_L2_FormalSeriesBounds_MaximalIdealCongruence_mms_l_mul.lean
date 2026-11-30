-- Prove2me | Theorems.hex_a0.hex_06.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mms_l_mul
-- name    : Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.mms_l_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T10:14:03.269933+00:00
-- url     : https://prove2.me/theorems/a00685e0-0aee-4169-8162-aefd24adb9a9
-- title:
--   Maximal Ideal Congruence: mms l mul
-- statement:
--   The Maximal Ideal Congruence construction uses the mms l mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/MaximalOfValuationGeOne.lean#L226-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/MaximalOfValuationGeOne.lean#L226-L229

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
variable {σ τ : Type}

theorem Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.mms_l_mul {f : MvPowerSeries σ C} (hf : IntS V f) : MMS V ((V.l : MvPowerSeries σ C) * f) := by sorry
