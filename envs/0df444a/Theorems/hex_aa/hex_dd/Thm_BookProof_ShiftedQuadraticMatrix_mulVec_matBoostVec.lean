-- Prove2me | Theorems.hex_aa.hex_dd.Thm_BookProof_ShiftedQuadraticMatrix_mulVec_matBoostVec
-- name    : BookProof.ShiftedQuadraticMatrix.mulVec_matBoostVec
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T12:46:55.772062+00:00
-- url     : https://prove2.me/theorems/aaddeda0-0272-4788-a457-3f17c7709b94
-- title:
--   `BookProof.ShiftedQuadraticMatrix.mulVec_matBoostVec` {A : Matrix (Fin d) (Fin d) ℝ} (hdet : IsUnit A.det) (b' : Fin d → ℝ) (i : Fin d) : ∑ j, A i j * (matBoostVec A b') j = -(b' i
-- statement:
--   Prove the following Lean 4 theorem from `ChapterShiftedQuadraticMatrixEsa`.
--
--   `BookProof.ShiftedQuadraticMatrix.mulVec_matBoostVec` {A : Matrix (Fin d) (Fin d) ℝ} (hdet : IsUnit A.det) (b' : Fin d → ℝ) (i : Fin d) : ∑ j, A i j * (matBoostVec A b') j = -(b' i) / 2
--
--   Formalization note: Lean 4 identifier `BookProof.ShiftedQuadraticMatrix.mulVec_matBoostVec`.

-- Generated from ChapterShiftedQuadraticMatrixEsa.lean — theorem BookProof.ShiftedQuadraticMatrix.mulVec_matBoostVec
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

theorem BookProof.ShiftedQuadraticMatrix.mulVec_matBoostVec {A : Matrix (Fin d) (Fin d) ℝ} (hdet : IsUnit A.det)
    (b' : Fin d → ℝ) (i : Fin d) :
    ∑ j, A i j * (matBoostVec A b') j = -(b' i) / 2 := by sorry
