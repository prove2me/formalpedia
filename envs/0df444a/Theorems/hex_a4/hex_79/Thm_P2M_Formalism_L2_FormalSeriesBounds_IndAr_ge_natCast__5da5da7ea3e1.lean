-- Prove2me | Theorems.hex_a4.hex_79.Thm_P2M_Formalism_L2_FormalSeriesBounds_IndAr_ge_natCast__5da5da7ea3e1
-- name    : P2M_Formalism_L2_FormalSeriesBounds_IndAr_ge_natCast__5da5da7ea3e1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:00:33.234238+00:00
-- url     : https://prove2.me/theorems/a47902a5-141c-5616-b830-03b332ba80fc
-- title:
--   P2 M Formalism L2 Formal Series Bounds Ind Ar ge nat Cast  5da5da7ea3e1: P2 M Formalism L2 Formal Series Bounds Ind Ar ge nat Cast  5da5da7ea3e1
-- statement:
--   The P2 M Formalism L2 Formal Series Bounds Ind Ar ge nat Cast  5da5da7ea3e1 construction uses the P2 M Formalism L2 Formal Series Bounds Ind Ar ge nat Cast  5da5da7ea3e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L206-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L206-L213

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

theorem P2M_Formalism_L2_FormalSeriesBounds_IndAr_ge_natCast__5da5da7ea3e1 (n : ℕ) : V.Ge 0 (n : C) := by sorry

alias «Formalism».«L2».«FormalSeriesBounds».«IndAr».«ge_natCast'» := P2M_Formalism_L2_FormalSeriesBounds_IndAr_ge_natCast__5da5da7ea3e1
