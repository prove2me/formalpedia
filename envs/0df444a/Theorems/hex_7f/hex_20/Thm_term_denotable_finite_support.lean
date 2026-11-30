-- Prove2me | Theorems.hex_7f.hex_20.Thm_term_denotable_finite_support
-- name    : term_denotable_finite_support
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T09:04:27.866237+00:00
-- url     : https://prove2.me/theorems/7f204594-e9f0-4b7d-bf77-abdca09411da
-- title:
--   `term_denotable_finite_support` (v : DenseCore) : (Function.support (v : ℕ → ℝ)).Finite
-- statement:
--   Prove the following Lean 4 theorem from `ChapterPaFreeCompletion`.
--
--   `term_denotable_finite_support` (v : DenseCore) : (Function.support (v : ℕ → ℝ)).Finite
--
--   Formalization note: Lean 4 identifier `term_denotable_finite_support`.

-- Generated from ChapterPaFreeCompletion.lean — theorem term_denotable_finite_support
import Definitions.hex_3d.hex_7a.Def_ChapterRieszFischer
import Mathlib
import Definitions.hex_42.hex_b3.Def_ChapterPaFreeCompletion
import Definitions.hex_4f.hex_6d.Def_ChapterA4


open Set
open Filter
open BookProof.ChapterRieszFischer

theorem term_denotable_finite_support (v : DenseCore) :
    (Function.support (v : ℕ → ℝ)).Finite := by sorry
