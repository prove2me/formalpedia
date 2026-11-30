-- Prove2me | Theorems.hex_9b.hex_3b.Thm_GlobalTheory_CompanionTheory_AbelBounds_sum_Iic_ext_zero
-- name    : GlobalTheory.CompanionTheory.AbelBounds.sum_Iic_ext_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:30:31.743445+00:00
-- url     : https://prove2.me/theorems/9b3bbb78-0f07-4833-838b-379f80102e35
-- title:
--   Abel Bounds: sum Iic ext zero
-- statement:
--   The Abel Bounds construction uses the sum Iic ext zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelSummationBound.lean#L64-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelSummationBound.lean#L64-L79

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

theorem GlobalTheory.CompanionTheory.AbelBounds.sum_Iic_ext_zero {N : ℕ} (D : Fin N → ℝ) (p : Fin N) :
    ∑ k ∈ Finset.Iic p, D k = ∑ k ∈ range ((p : ℕ) + 1), ext0 D k := by sorry
