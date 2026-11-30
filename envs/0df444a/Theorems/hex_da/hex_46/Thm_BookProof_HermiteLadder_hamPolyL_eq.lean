-- Prove2me | Theorems.hex_da.hex_46.Thm_BookProof_HermiteLadder_hamPolyL_eq
-- name    : BookProof.HermiteLadder.hamPolyL_eq
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T14:45:49.8432+00:00
-- url     : https://prove2.me/theorems/da464671-3fa5-449f-afc0-43cd21ce41c5
-- title:
--   `BookProof.HermiteLadder.hamPolyL_eq` (S : Finset (Fin d)) (q : MvPolynomial (Fin d) ℂ) : hamPolyL S q = -(∑ j ∈ S, coreDL j ∘ₗ coreDL j) + mulL q
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHermiteLadderOrder`.
--
--   `BookProof.HermiteLadder.hamPolyL_eq` (S : Finset (Fin d)) (q : MvPolynomial (Fin d) ℂ) : hamPolyL S q = -(∑ j ∈ S, coreDL j ∘ₗ coreDL j) + mulL q
--
--   Formalization note: Lean 4 identifier `BookProof.HermiteLadder.hamPolyL_eq`.

-- Generated from ChapterHermiteLadderOrder.lean — theorem BookProof.HermiteLadder.hamPolyL_eq
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_7a.hex_62.Def_ChapterDegSchrodingerCore
import Mathlib
import Definitions.hex_c5.hex_97.Def_ChapterHermiteLadderOrder
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_5a.hex_fc.Def_ChapterFockWeightedSchurEsa
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_14.hex_6e.Def_ChapterHermiteLadderShift
open BookProof.QgHermiteFriedrichs
open BookProof.HermiteLadder



open MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs BookProof.DegSchrodinger
open scoped ENNReal

noncomputable section

variable {d : ℕ}

theorem BookProof.HermiteLadder.hamPolyL_eq (S : Finset (Fin d)) (q : MvPolynomial (Fin d) ℂ) :
    hamPolyL S q = -(∑ j ∈ S, coreDL j ∘ₗ coreDL j) + mulL q := by sorry
