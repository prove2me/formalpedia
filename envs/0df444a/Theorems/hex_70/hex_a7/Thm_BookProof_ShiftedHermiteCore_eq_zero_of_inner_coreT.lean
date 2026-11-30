-- Prove2me | Theorems.hex_70.hex_a7.Thm_BookProof_ShiftedHermiteCore_eq_zero_of_inner_coreT
-- name    : BookProof.ShiftedHermiteCore.eq_zero_of_inner_coreT
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-09-18T01:14:36.791801+00:00
-- url     : https://prove2.me/theorems/70a7e79a-8e13-402d-abfa-fe75ff52e6c4
-- title:
--   The Lean 4 theorem `eq_zero_of_inner_coreT` in the `ChapterShiftedHermiteCore` chapter of the timepiece formalization
-- statement:
--   The Lean 4 theorem `eq_zero_of_inner_coreT` in the `ChapterShiftedHermiteCore` chapter of the timepiece formalization.
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterShiftedHermiteCore.lean

import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
-- Generated from ChapterShiftedHermiteCore.lean — theorem BookProof.ShiftedHermiteCore.eq_zero_of_inner_coreT
import Mathlib
import Definitions.hex_c6.hex_c6.Def_ChapterShiftedHermiteCore
import Definitions.hex_4a.hex_7b.Def_ChapterNavierStokesDiffFarisLavine
import Definitions.hex_c6.hex_c6.Def_ChapterShiftedHermiteCore
open BookProof.ShiftedHermiteCore










open MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HyperbolicQuadratic

noncomputable section

variable {d : ℕ}

theorem BookProof.ShiftedHermiteCore.eq_zero_of_inner_coreT (a k : Vd d) (v : L2d d)
    (h : ∀ z ∈ polyGaussCoreT a k, (inner ℂ z v : ℂ) = 0) : v = 0 := by sorry
