-- Prove2me | Theorems.hex_b1.hex_70.Thm_BookProof_HermiteBandHigher_mulOp_eq_mulXPoly
-- name    : BookProof.HermiteBandHigher.mulOp_eq_mulXPoly
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:06:01.772997+00:00
-- url     : https://prove2.me/theorems/b1702aa8-ce95-48b9-be05-80194ef0a799
-- title:
--   `BookProof.HermiteBandHigher.mulOp_eq_mulXPoly` (i : Fin d) : mulOp (X i : MvPolynomial (Fin d) ℂ) = mulXPoly i
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteBandCalculusHigher`.
--
--   `BookProof.HermiteBandHigher.mulOp_eq_mulXPoly` (i : Fin d) : mulOp (X i : MvPolynomial (Fin d) ℂ) = mulXPoly i
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteBandHigher.mulOp_eq_mulXPoly`.

-- Generated from ChapterHermiteBandCalculusHigher.lean — theorem BookProof.HermiteBandHigher.mulOp_eq_mulXPoly
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Mathlib
import Definitions.hex_20.hex_70.Def_ChapterHermiteBandCalculusHigher
import Definitions.hex_b1.hex_5d.Def_ChapterF7
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
open BookProof.ChapterF7
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteBandHigher



noncomputable section

open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HermiteBand BookProof.YangMillsHermite
open BookProof.NavierStokesFlow.DifferentialL2

variable {d : ℕ}

theorem BookProof.HermiteBandHigher.mulOp_eq_mulXPoly (i : Fin d) :
    mulOp (X i : MvPolynomial (Fin d) ℂ) = mulXPoly i := by sorry
