-- Prove2me | Theorems.hex_c6.hex_b7.Thm_Formalism_L2_FormalSeriesBounds_IndAr_cg_one_pow_lk
-- name    : Formalism.L2.FormalSeriesBounds.IndAr.cg_one_pow_lk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:49:34.865136+00:00
-- url     : https://prove2.me/theorems/c6b74d43-0cee-530b-918d-f05bbfd08c98
-- title:
--   Ind Ar: cg one pow lk
-- statement:
--   The Ind Ar construction uses the cg one pow lk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L244-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L244-L259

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

theorem Formalism.L2.FormalSeriesBounds.IndAr.cg_one_pow_lk {δ : ℝ} (hδ : 0 < δ) {e : C} (h : Cg V δ e 1) (k : ℕ) :
    Cg V (δ + k * min δ 1) (e ^ (V.l ^ k)) 1 := by sorry
