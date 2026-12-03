-- Prove2me | Theorems.hex_b5.hex_7b.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mms_frobTw_neg
-- name    : Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.mms_frobTw_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T05:11:32.583296+00:00
-- url     : https://prove2.me/theorems/b57b30b1-7176-5e79-a05e-602ff02e88a5
-- title:
--   Maximal Ideal Congruence: mms frob Tw neg
-- statement:
--   The Maximal Ideal Congruence construction uses the mms frob Tw neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/MaximalOfValuationGeOne.lean#L322-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/MaximalOfValuationGeOne.lean#L322-L330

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

theorem Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.mms_frobTw_neg {f : MvPowerSeries σ C} (hf : IntS V f) :
    MMS V (frobTw V.l (-f) + frobTw V.l f) := by sorry
