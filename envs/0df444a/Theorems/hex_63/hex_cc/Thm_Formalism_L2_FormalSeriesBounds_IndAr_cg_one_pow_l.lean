-- Prove2me | Theorems.hex_63.hex_cc.Thm_Formalism_L2_FormalSeriesBounds_IndAr_cg_one_pow_l
-- name    : Formalism.L2.FormalSeriesBounds.IndAr.cg_one_pow_l
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T17:14:05.007087+00:00
-- url     : https://prove2.me/theorems/63cc27fb-6e6a-52c1-8a38-d1844df87358
-- title:
--   Ind Ar: cg one pow l
-- statement:
--   The Ind Ar construction uses the cg one pow l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L215-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L215-L242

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

theorem Formalism.L2.FormalSeriesBounds.IndAr.cg_one_pow_l {δ : ℝ} (hδ : 0 < δ) {e : C} (h : Cg V δ e 1) :
    Cg V (δ + min δ 1) (e ^ V.l) 1 := by sorry
