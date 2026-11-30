-- Prove2me | Theorems.hex_48.hex_f5.Thm_GlobalTheory_SignedHC_word_eq
-- name    : GlobalTheory.SignedHC.word_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:58:56.310715+00:00
-- url     : https://prove2.me/theorems/48f58a95-56bd-5c5b-85a2-07b635f100ba
-- title:
--   Signed HC: word eq
-- statement:
--   The Signed HC construction uses the word eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L544-L546
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L544-L546

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC

theorem GlobalTheory.SignedHC.word_eq {S T : SPar} {L : List ℚ} (hL : L.Pairwise (· > ·)) (h : L.toFinset = entries S ∪ entries T) :
    word S T = L.map (letter S T) := by sorry
