-- Prove2me | Theorems.hex_51.hex_25.Thm_BookProof_CarlemanSimplex_mem_sInn
-- name    : BookProof.CarlemanSimplex.mem_sInn
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-07T22:46:08.430133+00:00
-- url     : https://prove2.me/theorems/512539b3-366c-48b2-ba1c-d2b580739a3e
-- title:
--   `BookProof.CarlemanSimplex.mem_sInn` {d N k : ℕ} {a : Fin d →₀ ℕ} : a ∈ sInn d N k ↔ deg a + k ≤ N
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCarlemanSimplex`.
--
--   `BookProof.CarlemanSimplex.mem_sInn` {d N k : ℕ} {a : Fin d →₀ ℕ} : a ∈ sInn d N k ↔ deg a + k ≤ N
--
--   Formalization note: Lean 4 identifier `BookProof.CarlemanSimplex.mem_sInn`.

-- Generated from ChapterCarlemanSimplex.lean — theorem BookProof.CarlemanSimplex.mem_sInn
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

theorem BookProof.CarlemanSimplex.mem_sInn {d N k : ℕ} {a : Fin d →₀ ℕ} : a ∈ sInn d N k ↔ deg a + k ≤ N := by sorry
