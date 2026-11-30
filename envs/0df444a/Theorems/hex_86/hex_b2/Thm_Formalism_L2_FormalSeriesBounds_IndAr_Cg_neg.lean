-- Prove2me | Theorems.hex_86.hex_b2.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_neg
-- name    : Formalism.L2.FormalSeriesBounds.IndAr.Cg.neg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:48:11.514126+00:00
-- url     : https://prove2.me/theorems/86b23e5a-7739-5547-81c0-3e288016115a
-- title:
--   Cg: neg
-- statement:
--   The Cg construction uses the neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L387-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L387-L390

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Theorems.hex_ca.hex_49.Thm_Formalism_BaseCaseIdentities_OrdGE_neg
import Theorems.hex_ba.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_neg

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
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]

theorem Formalism.L2.FormalSeriesBounds.IndAr.Cg.neg {δ : ℝ} {x y : C} (h : Cg V δ x y) : Cg V δ (-x) (-y) := by sorry
