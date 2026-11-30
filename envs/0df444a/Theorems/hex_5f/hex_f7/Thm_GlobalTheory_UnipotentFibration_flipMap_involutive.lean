-- Prove2me | Theorems.hex_5f.hex_f7.Thm_GlobalTheory_UnipotentFibration_flipMap_involutive
-- name    : GlobalTheory.UnipotentFibration.flipMap_involutive
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:49:29.464009+00:00
-- url     : https://prove2.me/theorems/5ff7bd69-0373-4777-aea6-3af1456f4e89
-- title:
--   Unipotent Fibration: flip Map involutive
-- statement:
--   The Unipotent Fibration construction uses the flip Map involutive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetIntegralEqZeroOfFibre.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetIntegralEqZeroOfFibre.lean#L62-L64

import Mathlib
import Definitions.hex_98.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.UnipotentFibration
variable {G : Type} [Group G]
variable {P N : Subgroup G} {hnorm : ∀ p ∈ P, ∀ n ∈ N, p * n * p⁻¹ ∈ N}

theorem GlobalTheory.UnipotentFibration.flipMap_involutive : Function.Involutive (flipMap N) := by sorry
