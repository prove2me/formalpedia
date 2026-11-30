-- Prove2me | Theorems.hex_a6.hex_31.Thm_BookProof_ShiftedQuadratic_shiftedHOp_symmetric
-- name    : BookProof.ShiftedQuadratic.shiftedHOp_symmetric
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T12:26:58.224233+00:00
-- url     : https://prove2.me/theorems/a6318a09-aa53-4b51-b671-c83d3c3c2957
-- title:
--   `BookProof.ShiftedQuadratic.shiftedHOp_symmetric` (c b b' : Fin d → ℝ) (hc : ∀ i, c i ≠ 0) : SymmetricOn (polyGaussCoreT (shiftVec c b) (boostVec c b')) (shiftedHOp (shiftVec c b)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterShiftedQuadraticEsa`.
--
--   `BookProof.ShiftedQuadratic.shiftedHOp_symmetric` (c b b' : Fin d → ℝ) (hc : ∀ i, c i ≠ 0) : SymmetricOn (polyGaussCoreT (shiftVec c b) (boostVec c b')) (shiftedHOp (shiftVec c b) (boostVec c b') c b b')
--
--   Formalization note: Lean 4 identifier `BookProof.ShiftedQuadratic.shiftedHOp_symmetric`.

-- Generated from ChapterShiftedQuadraticEsa.lean — theorem BookProof.ShiftedQuadratic.shiftedHOp_symmetric
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_c6.hex_c6.Def_ChapterShiftedHermiteCore
open BookProof.HermiteProductCore
open BookProof.HyperbolicQuadratic
open BookProof.ShiftedHermiteCore
open BookProof.ShiftedQuadratic



open MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HyperbolicQuadratic
open BookProof.ShiftedHermiteCore
open BookProof.FarisLavine
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

theorem BookProof.ShiftedQuadratic.shiftedHOp_symmetric (c b b' : Fin d → ℝ) (hc : ∀ i, c i ≠ 0) :
    SymmetricOn (polyGaussCoreT (shiftVec c b) (boostVec c b'))
      (shiftedHOp (shiftVec c b) (boostVec c b') c b b') := by sorry
