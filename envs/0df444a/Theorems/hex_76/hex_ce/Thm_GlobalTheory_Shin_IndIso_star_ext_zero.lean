-- Prove2me | Theorems.hex_76.hex_ce.Thm_GlobalTheory_Shin_IndIso_star_ext_zero
-- name    : GlobalTheory.Shin.IndIso.star_ext_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:10:24.681309+00:00
-- url     : https://prove2.me/theorems/76ce0ff4-7a75-56c3-8cd8-e55930fab5f4
-- title:
--   Ind Iso: star ext zero
-- statement:
--   The Ind Iso construction uses the star ext zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsInCharacterIsotypicPartTwistedInduction.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsInCharacterIsotypicPartTwistedInduction.lean#L15-L17

import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_08.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInCharacterIsotypicPartTwistedInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.IndIso

theorem GlobalTheory.Shin.IndIso.star_ext_zero {G : Type} [Group G] (H : Subgroup G) (c : H → ℂ) (z : G) :
    star (ext0 H c z) = ext0 H (fun h => star (c h)) z := by sorry
