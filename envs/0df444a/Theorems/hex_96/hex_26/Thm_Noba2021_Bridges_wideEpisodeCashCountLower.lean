-- Prove2me | Theorems.hex_96.hex_26.Thm_Noba2021_Bridges_wideEpisodeCashCountLower
-- name    : Noba2021.Bridges.wideEpisodeCashCountLower
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:57:51.027074+00:00
-- url     : https://prove2.me/theorems/96269435-bb8a-5ee3-87dd-751165817651
-- title:
--   Wide-band contact counts bound the normalized cumulative cash below
-- statement:
--   Opposite contacts fix the reserve gap at opposite endpoints. Each completed wide episode contributes a full width increment to the matching cumulative cash difference.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_b8.hex_0e.Thm_Noba2021_Bridges_countOfMonotoneClockPrefix
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.wideEpisodeCashCountLower (L R : ℝ≥0 → ℝ) (ε : ℝ) (hε : 0<ε)
    (hL : Monotone L) (hR : Monotone R) (hL0 : 0≤L 0) (hR0 : 0≤R 0)
    (U D : ℕ → WithTop ℝ≥0)
    (h : ∀ i, U i≤D i ∧ D i≤U (i+1))
    (hf : ∀ t : ℝ≥0, ∃ n, (t:WithTop ℝ≥0)<U n)
    (hu : ∀ (i : ℕ) (s : ℝ≥0), U i=(s:WithTop ℝ≥0) → L s-R s=ε)
    (hd : ∀ (i : ℕ) (s : ℝ≥0), D i=(s:WithTop ℝ≥0) → L s-R s=0) :
    ∀ t : ℝ≥0,
      (∑' i, if U i≤(t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) ≤ ENNReal.ofReal (L t/ε) ∧
      (∑' i, if D i≤(t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) ≤ ENNReal.ofReal (R t/ε) := by sorry
