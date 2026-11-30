-- Prove2me | Theorems.hex_4a.hex_b1.Thm_Formalism_L2_FormalSeriesBounds_IndAr_v_mul
-- name    : Formalism.L2.FormalSeriesBounds.IndAr.v_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:15:13.281628+00:00
-- url     : https://prove2.me/theorems/4ab13258-f93c-42bc-b29b-cb2b2dfc0f4f
-- title:
--   Ind Ar: v mul
-- statement:
--   The Ind Ar construction uses the v mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L152-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L152-L153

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

theorem Formalism.L2.FormalSeriesBounds.IndAr.v_mul {x y : C} (hx : V.v x = 0) (hy : V.v y = 0) : V.v (x * y) = 0 := by sorry
