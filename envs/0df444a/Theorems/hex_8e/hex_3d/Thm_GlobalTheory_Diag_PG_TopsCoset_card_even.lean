-- Prove2me | Theorems.hex_8e.hex_3d.Thm_GlobalTheory_Diag_PG_TopsCoset_card_even
-- name    : GlobalTheory.Diag.PG.TopsCoset.card_even
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:40:16.428538+00:00
-- url     : https://prove2.me/theorems/8e3d87a5-4b00-56b3-82d3-44dcbdce8eec
-- title:
--   Tops Coset: card even
-- statement:
--   The Tops Coset construction uses the card even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SecondLabelsNonempty.lean#L159-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SecondLabelsNonempty.lean#L159-L165

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG
open Formalism.BasicNotions
variable (D : D7)

theorem GlobalTheory.Diag.PG.TopsCoset.card_even {R : Ranks} {H : Host R} {J : ℕ} (h : TopsCoset H J) (hm : 2 * R.m ≤ 2 ^ R.e) :
    Even H.TT.card := by sorry
