-- Prove2me | Theorems.hex_76.hex_fd.Thm_BookProof_HermiteBand_IsBand1_add
-- name    : BookProof.HermiteBand.IsBand1.add
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-09-18T01:16:51.557829+00:00
-- url     : https://prove2.me/theorems/76fd6d5b-97c1-4e9f-9117-19754d04de28
-- title:
--   The Lean 4 theorem `add` in the `ChapterHermiteBandCalculus` chapter of the timepiece formalization
-- statement:
--   The Lean 4 theorem `add` in the `ChapterHermiteBandCalculus` chapter of the timepiece formalization.
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterHermiteBandCalculus.lean

import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
-- Generated from ChapterHermiteBandCalculus.lean — theorem BookProof.HermiteBand.IsBand1.add
import Mathlib
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
open BookProof.HermiteBand







noncomputable section

open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis

variable {d : ℕ}

























open BookProof.NavierStokesFlow.DifferentialL2 BookProof.FullQuadratic

theorem BookProof.HermiteBand.IsBand1.add {T S : MvPolynomial (Fin d) ℂ →ₗ[ℂ] MvPolynomial (Fin d) ℂ}
    (hT : IsBand1 T) (hS : IsBand1 S) : IsBand1 (T + S) := by sorry
