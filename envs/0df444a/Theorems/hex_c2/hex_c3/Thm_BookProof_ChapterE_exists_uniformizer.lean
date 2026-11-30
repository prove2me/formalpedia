-- Prove2me | Theorems.hex_c2.hex_c3.Thm_BookProof_ChapterE_exists_uniformizer
-- name    : BookProof.ChapterE.exists_uniformizer
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T23:10:31.739483+00:00
-- url     : https://prove2.me/theorems/c2c3cd39-487c-435a-b315-8ad1b80a3311
-- title:
--   `BookProof.ChapterE.exists_uniformizer` (n : ℕ) (hn : 1 ≤ n) : ∃ U : Matrix (Fin n) (Fin n) ℂ, Uᴴ * U = 1 ∧ ∀ i j, ‖U i j‖ ^ 2 = 1 / n
-- statement:
--   Prove the following Lean 4 theorem from `ChapterE`.
--
--   `BookProof.ChapterE.exists_uniformizer` (n : ℕ) (hn : 1 ≤ n) : ∃ U : Matrix (Fin n) (Fin n) ℂ, Uᴴ * U = 1 ∧ ∀ i j, ‖U i j‖ ^ 2 = 1 / n
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterE.exists_uniformizer`.

-- Generated from ChapterE.lean — theorem BookProof.ChapterE.exists_uniformizer
import Mathlib
import Definitions.hex_10.hex_f9.Def_ChapterE
open BookProof.ChapterE


open scoped Matrix BigOperators
open Filter
open scoped Topology

theorem BookProof.ChapterE.exists_uniformizer (n : ℕ) (hn : 1 ≤ n) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, Uᴴ * U = 1 ∧ ∀ i j, ‖U i j‖ ^ 2 = 1 / n := by sorry
