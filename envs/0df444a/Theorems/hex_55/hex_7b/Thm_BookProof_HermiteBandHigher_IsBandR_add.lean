-- Prove2me | Theorems.hex_55.hex_7b.Thm_BookProof_HermiteBandHigher_IsBandR_add
-- name    : BookProof.HermiteBandHigher.IsBandR.add
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:02:12.247594+00:00
-- url     : https://prove2.me/theorems/557b1a26-9219-401c-bd42-28405d4b5f79
-- title:
--   `BookProof.HermiteBandHigher.IsBandR.add` {r m : ℕ} {T S : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ} (hT : IsBandR r m T) (hS : IsBandR r m S) : IsBandR r m (T + S)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteBandCalculusHigher`.
--
--   `BookProof.HermiteBandHigher.IsBandR.add` {r m : ℕ} {T S : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ} (hT : IsBandR r m T) (hS : IsBandR r m S) : IsBandR r m (T + S)
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteBandHigher.IsBandR.add`.

-- Generated from ChapterHermiteBandCalculusHigher.lean — theorem BookProof.HermiteBandHigher.IsBandR.add
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Mathlib
import Definitions.hex_20.hex_70.Def_ChapterHermiteBandCalculusHigher
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
import Definitions.hex_9d.hex_97.Def_ChapterSirkFinitePrecision
open BookProof.HermiteBand
open BookProof.SirkFinitePrecision
open BookProof.SirkFinitePrecision.CertInterval
open BookProof.HermiteBandHigher



noncomputable section

open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HermiteBand BookProof.YangMillsHermite
open BookProof.NavierStokesFlow.DifferentialL2

variable {d : ℕ}

theorem BookProof.HermiteBandHigher.IsBandR.add {r m : ℕ} {T S : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ}
    (hT : IsBandR r m T) (hS : IsBandR r m S) : IsBandR r m (T + S) := by sorry
