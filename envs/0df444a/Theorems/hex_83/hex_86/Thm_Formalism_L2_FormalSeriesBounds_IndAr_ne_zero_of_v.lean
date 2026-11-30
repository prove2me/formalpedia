-- Prove2me | Theorems.hex_83.hex_86.Thm_Formalism_L2_FormalSeriesBounds_IndAr_ne_zero_of_v
-- name    : Formalism.L2.FormalSeriesBounds.IndAr.ne_zero_of_v
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:05:45.478039+00:00
-- url     : https://prove2.me/theorems/838663a7-3dec-43ea-9123-84b9a0ce04fd
-- title:
--   Ind Ar: ne zero of v
-- statement:
--   The Ind Ar construction uses the ne zero of v property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L138-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L138-L141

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

theorem Formalism.L2.FormalSeriesBounds.IndAr.ne_zero_of_v {x : C} (hx : V.v x = 0) : x ≠ 0 := by sorry
