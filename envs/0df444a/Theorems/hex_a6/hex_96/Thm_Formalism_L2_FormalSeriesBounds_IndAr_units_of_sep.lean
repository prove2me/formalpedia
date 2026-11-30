-- Prove2me | Theorems.hex_a6.hex_96.Thm_Formalism_L2_FormalSeriesBounds_IndAr_units_of_sep
-- name    : Formalism.L2.FormalSeriesBounds.IndAr.units_of_sep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:44:54.413787+00:00
-- url     : https://prove2.me/theorems/a6964e54-a398-57c8-95a9-884c4f2f2535
-- title:
--   Ind Ar: units of sep
-- statement:
--   The Ind Ar construction uses the units of sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L346-L379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePIndAr.lean#L346-L379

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

theorem Formalism.L2.FormalSeriesBounds.IndAr.units_of_sep (em : ZMod d → O →+* C) (hint : ∀ a x, V.Ge 0 (em a x)) (x : O) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : ∀ b : ZMod d, V.Ge δ (em (b + 1) x - em b x ^ V.l)) (b1 b2 : ZMod d)
    (h12 : V.v (em b1 x - em b2 x) = 0) (b : ZMod d) : V.v (em b x) = 0 := by sorry
