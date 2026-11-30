-- Prove2me | Theorems.hex_af.hex_3b.Thm_BookProof_HermiteBandHigher_prod_toMultiset_X
-- name    : BookProof.HermiteBandHigher.prod_toMultiset_X
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T12:07:49.473977+00:00
-- url     : https://prove2.me/theorems/af3bf40e-a03d-468b-b7b0-36bfd67f1dee
-- title:
--   `BookProof.HermiteBandHigher.prod_toMultiset_X` (s : Fin d →₀ ℕ) : ((s.toMultiset.map (fun i => (X i : MvPolynomial (Fin d) ℂ))).prod) = s.prod fun i k => (X i : MvPolynomial (Fin
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteBandCalculusHigher`.
--
--   `BookProof.HermiteBandHigher.prod_toMultiset_X` (s : Fin d →₀ ℕ) : ((s.toMultiset.map (fun i => (X i : MvPolynomial (Fin d) ℂ))).prod) = s.prod fun i k => (X i : MvPolynomial (Fin d) ℂ) ^ k
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteBandHigher.prod_toMultiset_X`.

-- Generated from ChapterHermiteBandCalculusHigher.lean — theorem BookProof.HermiteBandHigher.prod_toMultiset_X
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

theorem BookProof.HermiteBandHigher.prod_toMultiset_X (s : Fin d →₀ ℕ) :
    ((s.toMultiset.map (fun i => (X i : MvPolynomial (Fin d) ℂ))).prod)
      = s.prod fun i k => (X i : MvPolynomial (Fin d) ℂ) ^ k := by sorry
