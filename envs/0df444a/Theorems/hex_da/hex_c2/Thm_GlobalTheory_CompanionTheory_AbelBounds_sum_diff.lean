-- Prove2me | Theorems.hex_da.hex_c2.Thm_GlobalTheory_CompanionTheory_AbelBounds_sum_diff
-- name    : GlobalTheory.CompanionTheory.AbelBounds.sum_diff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:30:26.621041+00:00
-- url     : https://prove2.me/theorems/dac23098-ccab-45e2-9dc6-de33d1d36f33
-- title:
--   Abel Bounds: sum diff
-- statement:
--   The Abel Bounds construction uses the sum diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelSummationBound.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelSummationBound.lean#L19-L23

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

theorem GlobalTheory.CompanionTheory.AbelBounds.sum_diff (a : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ range n, (a p - a (p + 1)) = a 0 - a n := by sorry
