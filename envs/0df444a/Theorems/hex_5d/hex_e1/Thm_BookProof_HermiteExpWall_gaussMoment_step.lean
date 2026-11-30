-- Prove2me | Theorems.hex_5d.hex_e1.Thm_BookProof_HermiteExpWall_gaussMoment_step
-- name    : BookProof.HermiteExpWall.gaussMoment_step
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:08:21.700389+00:00
-- url     : https://prove2.me/theorems/5de14eb4-d30c-49d4-8bec-97ab5039888e
-- title:
--   `BookProof.HermiteExpWall.gaussMoment_step` (k : ℕ) : gaussMoment (k + 2) = ((k : ℝ) + 1) * gaussMoment k
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteExpWall`.
--
--   `BookProof.HermiteExpWall.gaussMoment_step` (k : ℕ) : gaussMoment (k + 2) = ((k : ℝ) + 1) * gaussMoment k
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteExpWall.gaussMoment_step`.

-- Generated from ChapterHermiteExpWall.lean — theorem BookProof.HermiteExpWall.gaussMoment_step
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Mathlib
import Definitions.hex_0c.hex_a3.Def_ChapterHermiteExpWall
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
open BookProof.HermiteProductCore
open BookProof.HermiteExpWall



open MeasureTheory Polynomial
open BookProof.HermiteCore BookProof.Starobinsky BookProof.QgHermiteCore
open BookProof.HermiteProductCore

noncomputable section

theorem BookProof.HermiteExpWall.gaussMoment_step (k : ℕ) : gaussMoment (k + 2) = ((k : ℝ) + 1) * gaussMoment k := by sorry
