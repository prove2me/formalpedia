-- Prove2me | Theorems.hex_91.hex_1c.Thm_Noba2021_Bridges_commonDecreasingCashLimitZero
-- name    : Noba2021.Bridges.commonDecreasingCashLimitZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:56:45.0236+00:00
-- url     : https://prove2.me/theorems/911c4517-346c-596b-83d6-ffc74d8f4f84
-- title:
--   A common decreasing limit vanishes if its two null covers are exhaustive
-- statement:
--   Dominate the common limiting Stieltjes measure by every prelimit cash measure, then use both contact covers.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_5a.hex_01.Thm_Noba2021_Bridges_decreasingCashLimit
import Theorems.hex_dc.hex_9d.Thm_Noba2021_Bridges_pathMeasureDominatedByCumulativeIncrements
import Theorems.hex_e2.hex_f3.Thm_Noba2021_Bridges_cumulativeCashZeroOfNullCover
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.commonDecreasingCashLimitZero (A B : ℕ → ℝ≥0 → ℝ)
    (hnA : ∀ n t, 0 ≤ A n t) (hnB : ∀ n t, 0 ≤ B n t)
    (hmA : ∀ n, Monotone (A n)) (hmB : ∀ n, Monotone (B n))
    (hrA : ∀ n t, ContinuousWithinAt (A n) (Ici t) t)
    (hrB : ∀ n t, ContinuousWithinAt (B n) (Ici t) t)
    (haA : ∀ t, Antitone (fun n => A n t))
    (haB : ∀ t, Antitone (fun n => B n t))
    (hgA : ∀ n m, n ≤ m → Monotone (fun t => A n t-A m t))
    (hgB : ∀ n m, n ≤ m → Monotone (fun t => B n t-B m t))
    (he : ∀ t, Tendsto (fun n => A n t-B n t) atTop (𝓝 0))
    (S T : ℕ → Set ℝ)
    (hcover : (⋃ k, S k) ∪ (⋃ k, T k) = univ)
    (hSA : ∀ k, ∃ n, pathMeasure (A n) (S k) = 0)
    (hTB : ∀ k, ∃ n, pathMeasure (B n) (T k) = 0) :
    ∀ t, Tendsto (fun n => A n t) atTop (𝓝 0) ∧ Tendsto (fun n => B n t) atTop (𝓝 0) := by sorry
