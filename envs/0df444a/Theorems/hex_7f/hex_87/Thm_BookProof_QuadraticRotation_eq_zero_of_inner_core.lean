-- Prove2me | Theorems.hex_7f.hex_87.Thm_BookProof_QuadraticRotation_eq_zero_of_inner_core
-- name    : BookProof.QuadraticRotation.eq_zero_of_inner_core
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T00:27:01.364208+00:00
-- url     : https://prove2.me/theorems/7f87e95f-2f77-4b6e-bed4-ab76dc603714
-- title:
--   The Lean 4 theorem `eq_zero_of_inner_core` in the `ChapterQuadraticRotationEsa` chapter of the timepiece formalization
-- statement:
--   The Lean 4 theorem `eq_zero_of_inner_core` in the `ChapterQuadraticRotationEsa` chapter of the timepiece formalization.
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterQuadraticRotationEsa.lean

-- Generated from ChapterQuadraticRotationEsa.lean — theorem BookProof.QuadraticRotation.eq_zero_of_inner_core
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

theorem BookProof.QuadraticRotation.eq_zero_of_inner_core (w : L2d d)
    (h : ∀ u ∈ polyGaussCore (d := d), (inner ℂ u w : ℂ) = 0) : w = 0 := by sorry
