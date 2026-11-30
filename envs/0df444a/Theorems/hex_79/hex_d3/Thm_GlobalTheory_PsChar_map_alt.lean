-- Prove2me | Theorems.hex_79.hex_d3.Thm_GlobalTheory_PsChar_map_alt
-- name    : GlobalTheory.PsChar.map_alt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:07:54.29984+00:00
-- url     : https://prove2.me/theorems/79d3c2a9-2b1d-4183-9ec2-b0f08ea8a3b9
-- title:
--   Ps Char: map alt
-- statement:
--   The Ps Char construction uses the map alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsPsCharOne.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsPsCharOne.lean#L16-L19

import Mathlib
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PsChar
variable {M A : Type*} [Monoid M] [CommRing A]

theorem GlobalTheory.PsChar.map_alt {B : Type*} [CommRing B] (f : A →+* B) (T : M → A) :
    ∀ (n : ℕ) (x : Fin n → M), f (alt T n x) = alt (fun g => f (T g)) n x
  := by sorry
