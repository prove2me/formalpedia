-- Prove2me | Theorems.hex_9c.hex_25.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyRes_red_zero_iff
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKeyRes.red_zero_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:38:33.308+00:00
-- url     : https://prove2.me/theorems/9c25afab-da7b-594e-9519-f340945a5cd0
-- title:
--   Row Tie PKey Res: red zero iff
-- statement:
--   The Row Tie PKey Res construction uses the red zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyRes2.lean#L100-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyRes2.lean#L100-L104

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_5d.hex_2a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyRes2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKeyRes
open RowTiePKey
variable {C : Type} [Field C] (V : VF C)
variable {V}

theorem Formalism.L2.FormalSeriesBounds.RowTiePKeyRes.red_zero_iff {O : Type} [CommRing O] (f : O →+* C) (hf : ∀ x, V.Ge 0 (f x)) (x : O) :
    red f hf x = 0 ↔ V.MM (f x) := by sorry
