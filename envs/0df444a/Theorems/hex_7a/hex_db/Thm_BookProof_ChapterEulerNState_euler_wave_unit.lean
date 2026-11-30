-- Prove2me | Theorems.hex_7a.hex_db.Thm_BookProof_ChapterEulerNState_euler_wave_unit
-- name    : BookProof.ChapterEulerNState.euler_wave_unit
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-08T03:32:30.134212+00:00
-- url     : https://prove2.me/theorems/7adbc387-9230-47b9-bc5f-779176c272d2
-- title:
--   `BookProof.ChapterEulerNState.euler_wave_unit` (θ : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) : ∑ k ∈ Finset.range n, (eulerWave θ n k) ^ 2 = 1
-- statement:
--   Prove the following Lean 4 theorem from `ChapterEulerNState`.
--
--   `BookProof.ChapterEulerNState.euler_wave_unit` (θ : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) : ∑ k ∈ Finset.range n, (eulerWave θ n k) ^ 2 = 1
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterEulerNState.euler_wave_unit`.

-- Generated from ChapterEulerNState.lean — theorem BookProof.ChapterEulerNState.euler_wave_unit
import Mathlib
import Definitions.hex_c7.hex_98.Def_ChapterEulerNState
import Definitions.hex_c3.hex_be.Def_ChapterDoubleSlit
open BookProof.ChapterDoubleSlit
open BookProof.ChapterEulerNState


open scoped BigOperators

theorem BookProof.ChapterEulerNState.euler_wave_unit (θ : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, (eulerWave θ n k) ^ 2 = 1 := by sorry
