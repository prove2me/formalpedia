-- Prove2me | Theorems.hex_81.hex_a5.Thm_Formalism_L2_FormalSeriesBounds_IndAr_frob_cg
-- name    : Formalism.L2.FormalSeriesBounds.IndAr.frob_cg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:13:53.019834+00:00
-- url     : https://prove2.me/theorems/81a5799a-7937-552f-8c34-96e37f579936
-- title:
--   Ind Ar: frob cg
-- statement:
--   The Ind Ar construction uses the frob cg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L332-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L332-L344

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
variable {O : Type} [CommRing O] {d : ℕ} [NeZero d]

theorem Formalism.L2.FormalSeriesBounds.IndAr.frob_cg (em : ZMod d → O →+* C) (hint : ∀ a x, V.Ge 0 (em a x)) (x : O) {δ : ℝ}
    (hδ : ∀ b : ZMod d, V.Ge δ (em (b + 1) x - em b x ^ V.l)) (b : ZMod d) (s : ℕ) :
    Cg V δ (em b x ^ (V.l ^ s)) (em (b + s) x) := by sorry
