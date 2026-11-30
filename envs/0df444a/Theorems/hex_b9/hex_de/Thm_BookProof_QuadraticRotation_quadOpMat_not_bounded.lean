-- Prove2me | Theorems.hex_b9.hex_de.Thm_BookProof_QuadraticRotation_quadOpMat_not_bounded
-- name    : BookProof.QuadraticRotation.quadOpMat_not_bounded
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T00:31:11.400948+00:00
-- url     : https://prove2.me/theorems/b9de7041-cb19-494b-bf5b-036c57bf39ca
-- title:
--   The Lean 4 theorem `quadOpMat_not_bounded` in the `ChapterQuadraticRotationEsa` chapter of the timepiece formalization
-- statement:
--   The Lean 4 theorem `quadOpMat_not_bounded` in the `ChapterQuadraticRotationEsa` chapter of the timepiece formalization.
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterQuadraticRotationEsa.lean

-- Generated from ChapterQuadraticRotationEsa.lean — theorem BookProof.QuadraticRotation.quadOpMat_not_bounded
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Mathlib
import Definitions.hex_a8.hex_0b.Def_ChapterQuadraticRotationEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_23.hex_db.Def_ChapterShiftedQuadraticMatrixEsa
open BookProof.HermiteProductCore
open BookProof.QuadraticRotation



open MeasureTheory MvPolynomial Matrix
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.FarisLavine
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HyperbolicQuadratic

noncomputable section

variable {d : ℕ}

theorem BookProof.QuadraticRotation.quadOpMat_not_bounded {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hA0 : A ≠ 0) :
    ¬ ∃ K : ℝ, ∀ f : polyGaussCore (d := d), ‖quadOpMat A f‖ ≤ K * ‖(f : L2d d)‖ := by sorry
