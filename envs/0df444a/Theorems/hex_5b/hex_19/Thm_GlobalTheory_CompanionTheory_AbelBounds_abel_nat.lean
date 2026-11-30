-- Prove2me | Theorems.hex_5b.hex_19.Thm_GlobalTheory_CompanionTheory_AbelBounds_abel_nat
-- name    : GlobalTheory.CompanionTheory.AbelBounds.abel_nat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:30:42.550413+00:00
-- url     : https://prove2.me/theorems/5b19f5ea-22fa-4013-9bd3-5fa0e40c2f59
-- title:
--   Abel Bounds: abel nat
-- statement:
--   The Abel Bounds construction uses the abel nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelSummationBound.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelSummationBound.lean#L7-L17

import Mathlib
import Definitions.hex_80.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelSummationBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AbelBounds

theorem GlobalTheory.CompanionTheory.AbelBounds.abel_nat (a D : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ range (n + 1), -a p * D p =
      ∑ p ∈ range n, (a p - a (p + 1)) * (-∑ k ∈ range (p + 1), D k)
        + a n * (-∑ k ∈ range (n + 1), D k) := by sorry
