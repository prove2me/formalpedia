-- Prove2me | Theorems.hex_b6.hex_36.Thm_BookProof_HermiteLadder_pgLp_zero_prime
-- name    : BookProof.HermiteLadder.pgLp_zero_prime
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T14:46:06.976459+00:00
-- url     : https://prove2.me/theorems/b636fdb2-2b61-40eb-bd17-43b9da44e7a8
-- title:
--   BookProof.HermiteLadder.pgLp_zero'
-- statement:
--   BookProof.HermiteLadder.pgLp_zero'

-- Generated from ChapterHermiteLadderOrder.lean — theorem BookProof.HermiteLadder.pgLp_zero'
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_7a.hex_62.Def_ChapterDegSchrodingerCore
import Mathlib
import Definitions.hex_c5.hex_97.Def_ChapterHermiteLadderOrder
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_5a.hex_fc.Def_ChapterFockWeightedSchurEsa
import Definitions.hex_14.hex_6e.Def_ChapterHermiteLadderShift
open BookProof.HermiteProductCore
open BookProof.HermiteLadder



open MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs BookProof.DegSchrodinger
open scoped ENNReal

noncomputable section

variable {d : ℕ}

theorem BookProof.HermiteLadder.pgLp_zero_prime : pgLp (0 : MvPolynomial (Fin d) ℂ) = 0 := by sorry
