-- Prove2me | Theorems.hex_63.hex_81.Thm_GlobalTheory_RationalIntegralCoordinates_exists_coords
-- name    : GlobalTheory.RationalIntegralCoordinates.exists_coords
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T19:14:50.293922+00:00
-- url     : https://prove2.me/theorems/63813fe6-3cb5-46eb-b2aa-ac85a5f4eb1b
-- title:
--   Rational Integral Coordinates: exists coords
-- statement:
--   The Rational Integral Coordinates construction uses the exists coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IntOfPrimeMulSq.lean#L5-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IntOfPrimeMulSq.lean#L5-L27

import Mathlib
import Definitions.hex_e4.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IntOfPrimeMulSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RationalIntegralCoordinates

theorem GlobalTheory.RationalIntegralCoordinates.exists_coords {d : ℕ} (hd : 0 < d) {r : ℂ} (hr : r ^ 2 = -(d : ℂ)) {z : ℂ}
    (hzK : z ∈ IntermediateField.adjoin ℚ ({r} : Set ℂ)) :
    ∃ a b : ℚ, z = (a : ℂ) + (b : ℂ) * r := by sorry
