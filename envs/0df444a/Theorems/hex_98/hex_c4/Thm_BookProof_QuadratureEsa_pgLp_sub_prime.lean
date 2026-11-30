-- Prove2me | Theorems.hex_98.hex_c4.Thm_BookProof_QuadratureEsa_pgLp_sub_prime
-- name    : BookProof.QuadratureEsa.pgLp_sub_prime
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-27T05:39:32.590443+00:00
-- url     : https://prove2.me/theorems/98c40baa-089b-4ffd-a87b-3a7f96914b92
-- title:
--   BookProof.QuadratureEsa.pgLp_sub'
-- statement:
--   BookProof.QuadratureEsa.pgLp_sub'

-- Generated from ChapterQuadratureEsa.lean — theorem BookProof.QuadratureEsa.pgLp_sub'
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_a1.hex_4f.Def_ChapterQuadratureEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
open BookProof.HermiteProductCore
open BookProof.QuadratureEsa



open MeasureTheory MvPolynomial FourierTransform
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.FarisLavine
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteRelative
open BookProof.YangMillsHermite
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

variable {d : ℕ}

theorem BookProof.QuadratureEsa.pgLp_sub_prime (p q : MvPolynomial (Fin d) ℂ) : pgLp (p - q) = pgLp p - pgLp q := by sorry
