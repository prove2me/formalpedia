-- Prove2me | Theorems.hex_94.hex_ae.Thm_Formalism_L2_FormalSeriesBounds_IndAr_valuation_nonneg_of_zero
-- name    : Formalism.L2.FormalSeriesBounds.IndAr.valuation_nonneg_of_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:04:34.033586+00:00
-- url     : https://prove2.me/theorems/94aebd4f-f1b0-5e3c-bb35-2f955cf3d82a
-- title:
--   Ind Ar: valuation nonneg of zero
-- statement:
--   The Ind Ar construction uses the valuation nonneg of zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L143-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L143-L146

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

theorem Formalism.L2.FormalSeriesBounds.IndAr.valuation_nonneg_of_zero {x : C} (hx : V.v x = 0) : V.Ge 0 x := by sorry
