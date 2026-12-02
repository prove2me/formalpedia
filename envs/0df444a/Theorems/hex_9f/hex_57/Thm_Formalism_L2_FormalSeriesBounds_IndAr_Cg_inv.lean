-- Prove2me | Theorems.hex_9f.hex_57.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_inv
-- name    : Formalism.L2.FormalSeriesBounds.IndAr.Cg.inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:43:25.207142+00:00
-- url     : https://prove2.me/theorems/9f570536-d7e0-529c-8a30-235acbd80ba7
-- title:
--   Cg: inv
-- statement:
--   The Cg construction uses the inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L166-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L166-L172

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

theorem Formalism.L2.FormalSeriesBounds.IndAr.Cg.inv {δ : ℝ} {x x' : C} (hx : V.v x = 0) (hx' : V.v x' = 0) (h : Cg V δ x x') : Cg V δ x⁻¹ x'⁻¹ := by sorry
