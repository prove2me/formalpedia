-- Prove2me | Theorems.hex_94.hex_f8.Thm_GlobalTheory_FiniteLengthCommutant_wellFounded_of_bounded
-- name    : GlobalTheory.FiniteLengthCommutant.wellFounded_of_bounded
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:31:51.747946+00:00
-- url     : https://prove2.me/theorems/94f8d29a-c93e-4c2f-bd50-0d9a67c77073
-- title:
--   Finite Length Commutant: well Founded of bounded
-- statement:
--   The Finite Length Commutant construction uses the well Founded of bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalSpanCommutant.lean#L172-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalSpanCommutant.lean#L172-L181

import Mathlib
import Definitions.hex_12.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanCommutant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiniteLengthCommutant

theorem GlobalTheory.FiniteLengthCommutant.wellFounded_of_bounded {α : Type} [PartialOrder α] (L : ℕ)
    (h : ∀ (m : ℕ) (N : Fin m → α), StrictMono N → m ≤ L) : WellFoundedLT α ∧ WellFoundedGT α := by sorry
