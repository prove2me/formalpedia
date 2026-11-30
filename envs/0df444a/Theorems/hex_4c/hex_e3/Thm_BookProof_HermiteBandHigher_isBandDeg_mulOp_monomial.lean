-- Prove2me | Theorems.hex_4c.hex_e3.Thm_BookProof_HermiteBandHigher_isBandDeg_mulOp_monomial
-- name    : BookProof.HermiteBandHigher.isBandDeg_mulOp_monomial
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:08:01.127309+00:00
-- url     : https://prove2.me/theorems/4ce3e45c-becf-4c31-a2ad-1ac10226f7c7
-- title:
--   `BookProof.HermiteBandHigher.isBandDeg_mulOp_monomial` (s : Fin d →₀ ℕ) (c : ℂ) : IsBandDeg s.degree (mulOp (monomial s c : MvPolynomial (Fin d) ℂ))
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteBandCalculusHigher`.
--
--   `BookProof.HermiteBandHigher.isBandDeg_mulOp_monomial` (s : Fin d →₀ ℕ) (c : ℂ) : IsBandDeg s.degree (mulOp (monomial s c : MvPolynomial (Fin d) ℂ))
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteBandHigher.isBandDeg_mulOp_monomial`.

-- Generated from ChapterHermiteBandCalculusHigher.lean — theorem BookProof.HermiteBandHigher.isBandDeg_mulOp_monomial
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

theorem BookProof.HermiteBandHigher.isBandDeg_mulOp_monomial (s : Fin d →₀ ℕ) (c : ℂ) :
    IsBandDeg s.degree (mulOp (monomial s c : MvPolynomial (Fin d) ℂ)) := by sorry
