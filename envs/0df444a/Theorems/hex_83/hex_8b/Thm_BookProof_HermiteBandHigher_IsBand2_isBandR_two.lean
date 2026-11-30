-- Prove2me | Theorems.hex_83.hex_8b.Thm_BookProof_HermiteBandHigher_IsBand2_isBandR_two
-- name    : BookProof.HermiteBandHigher.IsBand2.isBandR_two
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:04:25.930874+00:00
-- url     : https://prove2.me/theorems/838b0c14-bc8a-4a02-83c0-6f145925d296
-- title:
--   `BookProof.HermiteBandHigher.IsBand2.isBandR_two` {T : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ} : IsBand2 T → IsBandR 2 2 T
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteBandCalculusHigher`.
--
--   `BookProof.HermiteBandHigher.IsBand2.isBandR_two` {T : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ} : IsBand2 T → IsBandR 2 2 T
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteBandHigher.IsBand2.isBandR_two`.

-- Generated from ChapterHermiteBandCalculusHigher.lean — theorem BookProof.HermiteBandHigher.IsBand2.isBandR_two
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Mathlib
import Definitions.hex_20.hex_70.Def_ChapterHermiteBandCalculusHigher
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
open BookProof.HermiteBand
open BookProof.HermiteBandHigher



noncomputable section

open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HermiteBand BookProof.YangMillsHermite
open BookProof.NavierStokesFlow.DifferentialL2

variable {d : ℕ}

theorem BookProof.HermiteBandHigher.IsBand2.isBandR_two {T : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ} :
    IsBand2 T → IsBandR 2 2 T := by sorry
