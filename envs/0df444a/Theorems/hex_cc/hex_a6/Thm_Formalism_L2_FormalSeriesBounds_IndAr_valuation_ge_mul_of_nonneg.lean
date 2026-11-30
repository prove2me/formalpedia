-- Prove2me | Theorems.hex_cc.hex_a6.Thm_Formalism_L2_FormalSeriesBounds_IndAr_valuation_ge_mul_of_nonneg
-- name    : Formalism.L2.FormalSeriesBounds.IndAr.valuation_ge_mul_of_nonneg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:02:49.317482+00:00
-- url     : https://prove2.me/theorems/cca67770-13c1-5b7d-b78e-44c67de0a44c
-- title:
--   Ind Ar: valuation ge mul of nonneg
-- statement:
--   The Ind Ar construction uses the valuation ge mul of nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L87-L89

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.IndAr
variable {C : Type} [Field C] {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.IndAr.valuation_ge_mul_of_nonneg {w : ℝ} {a b : C} (ha : V.Ge w a) (hb : V.Ge 0 b) : V.Ge w (a * b) := by sorry
