-- Prove2me | Theorems.hex_b4.hex_a4.Thm_BookProof_HermiteBandHigher_isBandDeg_mulOp
-- name    : BookProof.HermiteBandHigher.isBandDeg_mulOp
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:08:00.33331+00:00
-- url     : https://prove2.me/theorems/b4a463b0-9a66-4013-8d98-4b330c0f4644
-- title:
--   `BookProof.HermiteBandHigher.isBandDeg_mulOp` (p : MvPolynomial (Fin d) ℂ) : IsBandDeg p.totalDegree (mulOp p)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteBandCalculusHigher`.
--
--   `BookProof.HermiteBandHigher.isBandDeg_mulOp` (p : MvPolynomial (Fin d) ℂ) : IsBandDeg p.totalDegree (mulOp p)
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteBandHigher.isBandDeg_mulOp`.

-- Generated from ChapterHermiteBandCalculusHigher.lean — theorem BookProof.HermiteBandHigher.isBandDeg_mulOp
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Mathlib
import Definitions.hex_20.hex_70.Def_ChapterHermiteBandCalculusHigher
import Definitions.hex_b1.hex_5d.Def_ChapterF7
open BookProof.ChapterF7
open BookProof.HermiteBandHigher



noncomputable section

open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HermiteBand BookProof.YangMillsHermite
open BookProof.NavierStokesFlow.DifferentialL2

variable {d : ℕ}

theorem BookProof.HermiteBandHigher.isBandDeg_mulOp (p : MvPolynomial (Fin d) ℂ) :
    IsBandDeg p.totalDegree (mulOp p) := by sorry
