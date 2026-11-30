-- Prove2me | Theorems.hex_74.hex_1b.Thm_P2M_Formalism_L2_FormalSeriesBounds_IndAr_mm_add__cfa5dd660122
-- name    : P2M_Formalism_L2_FormalSeriesBounds_IndAr_mm_add__cfa5dd660122
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:00:33.268339+00:00
-- url     : https://prove2.me/theorems/741b18ca-6bab-54b3-8301-901658003249
-- title:
--   P2 M Formalism L2 Formal Series Bounds Ind Ar mm add  cfa5dd660122: P2 M Formalism L2 Formal Series Bounds Ind Ar mm add  cfa5dd660122
-- statement:
--   The P2 M Formalism L2 Formal Series Bounds Ind Ar mm add  cfa5dd660122 construction uses the P2 M Formalism L2 Formal Series Bounds Ind Ar mm add  cfa5dd660122 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L304-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L304-L306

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

theorem P2M_Formalism_L2_FormalSeriesBounds_IndAr_mm_add__cfa5dd660122 {a b : C} (ha : V.MM a) (hb : V.MM b) : V.MM (a + b) := by sorry

alias «Formalism».«L2».«FormalSeriesBounds».«IndAr».«mm_add'» := P2M_Formalism_L2_FormalSeriesBounds_IndAr_mm_add__cfa5dd660122
