-- Prove2me | Theorems.hex_8b.hex_bf.Thm_BookProof_FreeEMField_Fbook_eq_emFieldStrength_of_commute
-- name    : BookProof.FreeEMField.Fbook_eq_emFieldStrength_of_commute
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-08T10:25:17.271986+00:00
-- url     : https://prove2.me/theorems/8bbfd391-c78e-49c3-b91b-23d650217510
-- title:
--   `BookProof.FreeEMField.Fbook_eq_emFieldStrength_of_commute` (δ : Fin 3 → R → R) (g : ℝ) (A : Fin 3 → R) (hcommute : ∀ j k, A j * A k = A k * A j) (j k : Fin 3) : Fbook δ g A j k =
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeEMField`.
--
--   `BookProof.FreeEMField.Fbook_eq_emFieldStrength_of_commute` (δ : Fin 3 → R → R) (g : ℝ) (A : Fin 3 → R) (hcommute : ∀ j k, A j * A k = A k * A j) (j k : Fin 3) : Fbook δ g A j k = emFieldStrength δ A j k
--
--   Formalization note: Lean 4 identifier `BookProof.FreeEMField.Fbook_eq_emFieldStrength_of_commute`.

-- Generated from ChapterFreeEMField.lean — theorem BookProof.FreeEMField.Fbook_eq_emFieldStrength_of_commute
import Mathlib
import Definitions.hex_98.hex_1b.Def_ChapterFreeEMField
import Definitions.hex_87.hex_da.Def_ChapterYangMillsFieldStrength
open BookProof.YangMillsFieldStrength
open BookProof.FreeEMField



open BookProof.YangMillsFieldStrength


variable {R : Type*} [Ring R]

variable {R : Type*} [Ring R] [Algebra ℂ R]

theorem BookProof.FreeEMField.Fbook_eq_emFieldStrength_of_commute
    (δ : Fin 3 → R → R) (g : ℝ) (A : Fin 3 → R)
    (hcommute : ∀ j k, A j * A k = A k * A j) (j k : Fin 3) :
    Fbook δ g A j k = emFieldStrength δ A j k := by sorry
