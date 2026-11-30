-- Prove2me | Theorems.hex_5e.hex_07.Thm_BookProof_CarlemanSimplex_deg_tsub_of_le
-- name    : BookProof.CarlemanSimplex.deg_tsub_of_le
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-07T22:45:54.106195+00:00
-- url     : https://prove2.me/theorems/5e076266-20b3-40b5-9c99-2ddeb6631f29
-- title:
--   `BookProof.CarlemanSimplex.deg_tsub_of_le` {P a : Fin d →₀ ℕ} (h : P ≤ a) : deg (a - P) + deg P = deg a
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCarlemanSimplex`.
--
--   `BookProof.CarlemanSimplex.deg_tsub_of_le` {P a : Fin d →₀ ℕ} (h : P ≤ a) : deg (a - P) + deg P = deg a
--
--   Formalization note: Lean 4 identifier `BookProof.CarlemanSimplex.deg_tsub_of_le`.

-- Generated from ChapterCarlemanSimplex.lean — theorem BookProof.CarlemanSimplex.deg_tsub_of_le
import Definitions.hex_81.hex_6a.Def_ChapterHermiteCarlemanEsaPromoted
import Definitions.hex_d9.hex_61.Def_ChapterCarlemanTwoStepPromoted
import Mathlib
import Definitions.hex_4e.hex_94.Def_ChapterCarlemanSimplexPromoted
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
open BookProof.CarlemanSimplex



open Finset
open BookProof.HermiteCarleman BookProof.CarlemanTwoStep

noncomputable section

variable {d : ℕ}

theorem BookProof.CarlemanSimplex.deg_tsub_of_le {P a : Fin d →₀ ℕ} (h : P ≤ a) : deg (a - P) + deg P = deg a := by sorry
