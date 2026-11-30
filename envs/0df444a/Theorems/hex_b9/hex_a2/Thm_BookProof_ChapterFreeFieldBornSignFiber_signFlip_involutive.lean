-- Prove2me | Theorems.hex_b9.hex_a2.Thm_BookProof_ChapterFreeFieldBornSignFiber_signFlip_involutive
-- name    : BookProof.ChapterFreeFieldBornSignFiber.signFlip_involutive
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T06:56:46.029019+00:00
-- url     : https://prove2.me/theorems/b9a224e8-6d6c-41df-a614-b6cabe3248f9
-- title:
--   `BookProof.ChapterFreeFieldBornSignFiber.signFlip_involutive` {s : Fin n → ℝ} (hs : ∀ k, s k = 1 ∨ s k = -1) (x : EuclideanSpace ℝ (Fin n)) : signFlip s (signFlip s x) = x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeFieldBornSignFiber`.
--
--   `BookProof.ChapterFreeFieldBornSignFiber.signFlip_involutive` {s : Fin n → ℝ} (hs : ∀ k, s k = 1 ∨ s k = -1) (x : EuclideanSpace ℝ (Fin n)) : signFlip s (signFlip s x) = x
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterFreeFieldBornSignFiber.signFlip_involutive`.

-- Generated from ChapterFreeFieldBornSignFiber.lean — theorem BookProof.ChapterFreeFieldBornSignFiber.signFlip_involutive
import Definitions.hex_b6.hex_03.Def_ChapterFreeFieldBorn
import Definitions.hex_3c.hex_9f.Def_ChapterFreeFieldBornSignGauge
import Mathlib
import Definitions.hex_48.hex_0c.Def_ChapterFreeFieldBornSignFiber
open BookProof.ChapterFreeFieldBornSignFiber

variable {n : ℕ}


open MeasureTheory
open BookProof.ChapterFreeFieldBorn BookProof.ChapterFreeFieldBornSignGauge

theorem BookProof.ChapterFreeFieldBornSignFiber.signFlip_involutive {s : Fin n → ℝ} (hs : ∀ k, s k = 1 ∨ s k = -1)
    (x : EuclideanSpace ℝ (Fin n)) :
    signFlip s (signFlip s x) = x := by sorry
