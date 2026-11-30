-- Prove2me | Theorems.hex_65.hex_58.Thm_GlobalTheory_infinite_rootsOfUnity_of_isAlgClosed
-- name    : GlobalTheory.infinite_rootsOfUnity_of_isAlgClosed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:28:28.500145+00:00
-- url     : https://prove2.me/theorems/6558b0c9-d895-4eae-8b23-3b34ea126db8
-- title:
--   Global Theory: infinite roots Of Unity of is Alg Closed
-- statement:
--   The Global Theory construction uses the infinite roots Of Unity of is Alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherCoordinatesSInfRootsOfUnityEqBot.lean#L5-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherCoordinatesSInfRootsOfUnityEqBot.lean#L5-L17

import Mathlib
import Definitions.hex_c2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherCoordinatesSInfRootsOfUnityEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.infinite_rootsOfUnity_of_isAlgClosed (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    {z : K | ∃ n : ℕ, 0 < n ∧ z ^ n = 1}.Infinite := by sorry
