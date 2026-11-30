-- Prove2me | Theorems.hex_4f.hex_84.Thm_BookProof_ShiftedQuadraticMatrix_rotConj_isHermitian
-- name    : BookProof.ShiftedQuadraticMatrix.rotConj_isHermitian
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T12:49:11.90424+00:00
-- url     : https://prove2.me/theorems/4f8430b6-577a-4c7e-ac15-2530774f0bab
-- title:
--   `BookProof.ShiftedQuadraticMatrix.rotConj_isHermitian` (O : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) : (rotConj O c).IsHermitian
-- statement:
--   Prove the following Lean 4 theorem from `ChapterShiftedQuadraticMatrixEsa`.
--
--   `BookProof.ShiftedQuadraticMatrix.rotConj_isHermitian` (O : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) : (rotConj O c).IsHermitian
--
--   Formalization note: Lean 4 identifier `BookProof.ShiftedQuadraticMatrix.rotConj_isHermitian`.

-- Generated from ChapterShiftedQuadraticMatrixEsa.lean — theorem BookProof.ShiftedQuadraticMatrix.rotConj_isHermitian
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_a8.hex_0b.Def_ChapterQuadraticRotationEsa
import Definitions.hex_c6.hex_c6.Def_ChapterShiftedHermiteCore
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_23.hex_db.Def_ChapterShiftedQuadraticMatrixEsa
open BookProof.ShiftedQuadraticMatrix



open MeasureTheory MvPolynomial Matrix
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HyperbolicQuadratic
open BookProof.QuadraticRotation
open BookProof.ShiftedHermiteCore
open BookProof.ShiftedQuadratic
open BookProof.FarisLavine
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

theorem BookProof.ShiftedQuadraticMatrix.rotConj_isHermitian (O : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) :
    (rotConj O c).IsHermitian := by sorry
