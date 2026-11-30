-- Prove2me | Theorems.hex_4b.hex_bc.Thm_BookProof_ShiftedQuadraticMatrix_mulVec_matShiftVec
-- name    : BookProof.ShiftedQuadraticMatrix.mulVec_matShiftVec
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T12:46:39.732726+00:00
-- url     : https://prove2.me/theorems/4bbc1919-0829-4d80-b1a7-a7ab13afbdaa
-- title:
--   `BookProof.ShiftedQuadraticMatrix.mulVec_matShiftVec` {A : Matrix (Fin d) (Fin d) ℝ} (hdet : IsUnit A.det) (b : Fin d → ℝ) (i : Fin d) : ∑ j, A i j * (matShiftVec A b) j = -2 * b i
-- statement:
--   Prove the following Lean 4 theorem from `ChapterShiftedQuadraticMatrixEsa`.
--
--   `BookProof.ShiftedQuadraticMatrix.mulVec_matShiftVec` {A : Matrix (Fin d) (Fin d) ℝ} (hdet : IsUnit A.det) (b : Fin d → ℝ) (i : Fin d) : ∑ j, A i j * (matShiftVec A b) j = -2 * b i
--
--   Formalization note: Lean 4 identifier `BookProof.ShiftedQuadraticMatrix.mulVec_matShiftVec`.

-- Generated from ChapterShiftedQuadraticMatrixEsa.lean — theorem BookProof.ShiftedQuadraticMatrix.mulVec_matShiftVec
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

theorem BookProof.ShiftedQuadraticMatrix.mulVec_matShiftVec {A : Matrix (Fin d) (Fin d) ℝ} (hdet : IsUnit A.det)
    (b : Fin d → ℝ) (i : Fin d) :
    ∑ j, A i j * (matShiftVec A b) j = -2 * b i := by sorry
