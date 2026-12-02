-- Prove2me | Theorems.hex_58.hex_51.Thm_Formalism_L2_FormalSeriesBounds_IndAr_ge_l_pow_d
-- name    : Formalism.L2.FormalSeriesBounds.IndAr.ge_l_pow_d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:15:25.077347+00:00
-- url     : https://prove2.me/theorems/58515675-c0d0-46ff-88a8-064fe03b8564
-- title:
--   Ind Ar: ge l pow d
-- statement:
--   The Ind Ar construction uses the ge l pow d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L397-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L397-L401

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
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]

theorem Formalism.L2.FormalSeriesBounds.IndAr.ge_l_pow_d : V.Ge 1 ((V.l : C) ^ d) := by sorry
