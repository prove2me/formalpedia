-- Prove2me | Theorems.hex_58.hex_4c.Thm_BookProof_ShiftedQuadraticMatrix_shiftedHMatCore_dense
-- name    : BookProof.ShiftedQuadraticMatrix.shiftedHMatCore_dense
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T12:47:42.039826+00:00
-- url     : https://prove2.me/theorems/584c807d-bdec-46b3-a20c-eaf0fccddcdf
-- title:
--   `BookProof.ShiftedQuadraticMatrix.shiftedHMatCore_dense` {A : Matrix (Fin d) (Fin d) ℝ} (b b' : Fin d → ℝ) : Dense ((polyGaussCoreT (matShiftVec A b) (matBoostVec A b') : Submodule
-- statement:
--   Prove the following Lean 4 theorem from `ChapterShiftedQuadraticMatrixEsa`.
--
--   `BookProof.ShiftedQuadraticMatrix.shiftedHMatCore_dense` {A : Matrix (Fin d) (Fin d) ℝ} (b b' : Fin d → ℝ) : Dense ((polyGaussCoreT (matShiftVec A b) (matBoostVec A b') : Submodule ℂ (L2d d)) : Set (L2d d))
--
--   Formalization note: Lean 4 identifier `BookProof.ShiftedQuadraticMatrix.shiftedHMatCore_dense`.

-- Generated from ChapterShiftedQuadraticMatrixEsa.lean — theorem BookProof.ShiftedQuadraticMatrix.shiftedHMatCore_dense
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_a8.hex_0b.Def_ChapterQuadraticRotationEsa
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_23.hex_db.Def_ChapterShiftedQuadraticMatrixEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_c6.hex_c6.Def_ChapterShiftedHermiteCore
open BookProof.HermiteProductCore
open BookProof.ShiftedHermiteCore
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

theorem BookProof.ShiftedQuadraticMatrix.shiftedHMatCore_dense {A : Matrix (Fin d) (Fin d) ℝ} (b b' : Fin d → ℝ) :
    Dense ((polyGaussCoreT (matShiftVec A b) (matBoostVec A b')
      : Submodule ℂ (L2d d)) : Set (L2d d)) := by sorry
