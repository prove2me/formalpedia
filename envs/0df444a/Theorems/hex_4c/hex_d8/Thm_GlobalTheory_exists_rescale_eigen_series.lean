-- Prove2me | Theorems.hex_4c.hex_d8.Thm_GlobalTheory_exists_rescale_eigen_series
-- name    : GlobalTheory.exists_rescale_eigen_series
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:26:29.49586+00:00
-- url     : https://prove2.me/theorems/4cd8cd7c-95d9-4feb-b95c-6cfa2c33506f
-- title:
--   Global Theory: exists rescale eigen series
-- statement:
--   The Global Theory construction uses the exists rescale eigen series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRescaleEigenSeriesZero.lean#L49-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRescaleEigenSeriesZero.lean#L49-L60

import Mathlib
import Definitions.hex_94.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRescaleEigenSeriesZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
open GlobalTheory

theorem GlobalTheory.exists_rescale_eigen_series : ∀ {F : Type} [Field F] (p : F⟦X⟧) (χ κ : F) (n : ℕ), constantCoeff p ≠ 0 → κ ≠ 0 → χ ≠ 0 → (∀ k : ℕ, 0 < k → χ ^ k ≠ 1) → ∃ h : F⟦X⟧, constantCoeff h = 1 ∧ C κ * rescale χ (X ^ n * h) - X ^ n * h = C ((κ * χ ^ n - 1) / constantCoeff p) * (p * (X ^ n * h)) := by sorry
