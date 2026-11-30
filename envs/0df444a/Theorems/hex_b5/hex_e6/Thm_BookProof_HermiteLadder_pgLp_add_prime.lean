-- Prove2me | Theorems.hex_b5.hex_e6.Thm_BookProof_HermiteLadder_pgLp_add_prime
-- name    : BookProof.HermiteLadder.pgLp_add_prime
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T14:45:40.900381+00:00
-- url     : https://prove2.me/theorems/b5e6d3ab-e7ea-4ce3-85b0-4dc406b03e11
-- title:
--   BookProof.HermiteLadder.pgLp_add'
-- statement:
--   BookProof.HermiteLadder.pgLp_add'

-- Generated from ChapterHermiteLadderOrder.lean — theorem BookProof.HermiteLadder.pgLp_add'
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

theorem BookProof.HermiteLadder.pgLp_add_prime (p q : MvPolynomial (Fin d) ℂ) : pgLp (p + q) = pgLp p + pgLp q := by sorry
