-- Prove2me | Theorems.hex_84.hex_42.Thm_BookProof_QuadraticRotation_quadOpMat_symmetric
-- name    : BookProof.QuadraticRotation.quadOpMat_symmetric
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T04:58:11.033972+00:00
-- url     : https://prove2.me/theorems/8442e69f-c116-41c2-a34e-453a44156e29
-- title:
--   The Lean 4 theorem `quadOpMat_symmetric` in the `ChapterQuadraticRotationEsa` chapter of the timepiece formalization
-- statement:
--   Formal statement of `BookProof.QuadraticRotation.quadOpMat_symmetric` from the timepiece Lean 4 formalization.
-- source:
--   https://github.com/leonardopedro/timepiece

-- Generated from ChapterQuadraticRotationEsa.lean — theorem BookProof.QuadraticRotation.quadOpMat_symmetric
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Mathlib
import Definitions.hex_a8.hex_0b.Def_ChapterQuadraticRotationEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
open BookProof.HermiteProductCore
open BookProof.QuadraticRotation



open MeasureTheory MvPolynomial Matrix
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.FarisLavine
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HyperbolicQuadratic

noncomputable section

variable {d : ℕ}

theorem BookProof.QuadraticRotation.quadOpMat_symmetric {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    SymmetricOn (polyGaussCore (d := d)) (quadOpMat A) := by sorry
