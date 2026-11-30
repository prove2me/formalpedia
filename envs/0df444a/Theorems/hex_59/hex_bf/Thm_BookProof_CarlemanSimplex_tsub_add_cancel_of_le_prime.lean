-- Prove2me | Theorems.hex_59.hex_bf.Thm_BookProof_CarlemanSimplex_tsub_add_cancel_of_le_prime
-- name    : BookProof.CarlemanSimplex.tsub_add_cancel_of_le_prime
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-07T22:44:59.627822+00:00
-- url     : https://prove2.me/theorems/59bfb623-27fd-441d-8cf6-41dd21d31364
-- title:
--   BookProof.CarlemanSimplex.tsub_add_cancel_of_le'
-- statement:
--   BookProof.CarlemanSimplex.tsub_add_cancel_of_le'

-- Generated from ChapterCarlemanSimplex.lean — theorem BookProof.CarlemanSimplex.tsub_add_cancel_of_le'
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

theorem BookProof.CarlemanSimplex.tsub_add_cancel_of_le_prime {P a : Fin d →₀ ℕ} (h : P ≤ a) : a - P + P = a := by sorry
