-- Prove2me | Theorems.hex_bd.hex_f0.Thm_BookProof_HermiteExpWall_integral_gaussPoly_sq
-- name    : BookProof.HermiteExpWall.integral_gaussPoly_sq
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:11:14.2853+00:00
-- url     : https://prove2.me/theorems/bdf0881e-bc0c-4208-9fce-d31fd9185858
-- title:
--   `BookProof.HermiteExpWall.integral_gaussPoly_sq` (q : Polynomial ℝ) : ∫ x : ℝ, gaussPoly q x ^ 2 = gint (q * q)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteExpWall`.
--
--   `BookProof.HermiteExpWall.integral_gaussPoly_sq` (q : Polynomial ℝ) : ∫ x : ℝ, gaussPoly q x ^ 2 = gint (q * q)
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteExpWall.integral_gaussPoly_sq`.

-- Generated from ChapterHermiteExpWall.lean — theorem BookProof.HermiteExpWall.integral_gaussPoly_sq
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Mathlib
import Definitions.hex_0c.hex_a3.Def_ChapterHermiteExpWall
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
open BookProof.HermiteCore
open BookProof.QgHermiteCore
open BookProof.HermiteExpWall



open MeasureTheory Polynomial
open BookProof.HermiteCore BookProof.Starobinsky BookProof.QgHermiteCore
open BookProof.HermiteProductCore

noncomputable section

theorem BookProof.HermiteExpWall.integral_gaussPoly_sq (q : Polynomial ℝ) :
    ∫ x : ℝ, gaussPoly q x ^ 2 = gint (q * q) := by sorry
