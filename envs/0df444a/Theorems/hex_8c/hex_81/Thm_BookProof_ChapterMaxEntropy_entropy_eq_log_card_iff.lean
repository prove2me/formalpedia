-- Prove2me | Theorems.hex_8c.hex_81.Thm_BookProof_ChapterMaxEntropy_entropy_eq_log_card_iff
-- name    : BookProof.ChapterMaxEntropy.entropy_eq_log_card_iff
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T13:02:04.228754+00:00
-- url     : https://prove2.me/theorems/8c818172-9ff6-4758-b8d5-d9c3941166a2
-- title:
--   `BookProof.ChapterMaxEntropy.entropy_eq_log_card_iff` [Nonempty α] {p : α → ℝ} (hp : IsProb p) : entropy p = Real.log (Fintype.card α) ↔ p = uniform α
-- statement:
--   Prove the following Lean 4 theorem from `ChapterMaxEntropy`.
--
--   `BookProof.ChapterMaxEntropy.entropy_eq_log_card_iff` [Nonempty α] {p : α → ℝ} (hp : IsProb p) : entropy p = Real.log (Fintype.card α) ↔ p = uniform α
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterMaxEntropy.entropy_eq_log_card_iff`.

-- Generated from ChapterMaxEntropy.lean — theorem BookProof.ChapterMaxEntropy.entropy_eq_log_card_iff
import Mathlib
import Definitions.hex_a8.hex_4e.Def_ChapterMaxEntropy
import Definitions.hex_8c.hex_7a.Def_ChapterA3n
import Definitions.hex_40.hex_84.Def_ChapterDutchBook
import Definitions.hex_15.hex_3c.Def_ChapterIrreversible
open BookProof.ChapterA3n
open BookProof.ChapterDutchBook
open BookProof.ChapterIrreversible
open BookProof.ChapterMaxEntropy


open Real BigOperators Finset


variable {α : Type*} [Fintype α]

theorem BookProof.ChapterMaxEntropy.entropy_eq_log_card_iff [Nonempty α] {p : α → ℝ} (hp : IsProb p) :
    entropy p = Real.log (Fintype.card α) ↔ p = uniform α := by sorry
