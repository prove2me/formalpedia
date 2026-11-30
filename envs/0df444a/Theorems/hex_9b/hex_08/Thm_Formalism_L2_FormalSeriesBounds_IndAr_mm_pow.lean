-- Prove2me | Theorems.hex_9b.hex_08.Thm_Formalism_L2_FormalSeriesBounds_IndAr_mm_pow
-- name    : Formalism.L2.FormalSeriesBounds.IndAr.mm_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:14:03.072055+00:00
-- url     : https://prove2.me/theorems/9b08f795-a454-5f69-9c94-1ae00e1f0080
-- title:
--   Ind Ar: mm pow
-- statement:
--   The Ind Ar construction uses the mm pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L322-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L322-L328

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

theorem Formalism.L2.FormalSeriesBounds.IndAr.mm_pow {a : C} (ha : V.MM a) (hi : V.Ge 0 a) {n : ℕ} (hn : n ≠ 0) : V.MM (a ^ n) := by sorry
