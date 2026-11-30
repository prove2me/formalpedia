-- Prove2me | Theorems.hex_be.hex_aa.Thm_BookProof_HermiteBandHigher_gpow_add
-- name    : BookProof.HermiteBandHigher.gpow_add
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:00:35.347974+00:00
-- url     : https://prove2.me/theorems/beaacb97-fffc-4ff5-a0f5-5e6773dbf01f
-- title:
--   `BookProof.HermiteBandHigher.gpow_add` (m m' n : ℕ) : gpow (m + m') n = gpow m n * gpow m' n
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteBandCalculusHigher`.
--
--   `BookProof.HermiteBandHigher.gpow_add` (m m' n : ℕ) : gpow (m + m') n = gpow m n * gpow m' n
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteBandHigher.gpow_add`.

-- Generated from ChapterHermiteBandCalculusHigher.lean — theorem BookProof.HermiteBandHigher.gpow_add
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Mathlib
import Definitions.hex_20.hex_70.Def_ChapterHermiteBandCalculusHigher
open BookProof.HermiteBandHigher



noncomputable section

open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HermiteBand BookProof.YangMillsHermite
open BookProof.NavierStokesFlow.DifferentialL2

variable {d : ℕ}

theorem BookProof.HermiteBandHigher.gpow_add (m m' n : ℕ) : gpow (m + m') n = gpow m n * gpow m' n := by sorry
