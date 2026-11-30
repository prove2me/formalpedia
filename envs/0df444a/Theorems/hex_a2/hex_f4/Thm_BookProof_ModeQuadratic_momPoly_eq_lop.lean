-- Prove2me | Theorems.hex_a2.hex_f4.Thm_BookProof_ModeQuadratic_momPoly_eq_lop
-- name    : BookProof.ModeQuadratic.momPoly_eq_lop
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T12:34:28.934813+00:00
-- url     : https://prove2.me/theorems/a2f4139f-42d9-4c43-b577-cf17ca72ef95
-- title:
--   `BookProof.ModeQuadratic.momPoly_eq_lop` (i : Fin d) : momPoly (d := d) i = (Complex.I / 2) • lop (-1) i
-- statement:
--   Prove the following Lean 4 theorem from `ChapterModeQuadraticEsa`.
--
--   `BookProof.ModeQuadratic.momPoly_eq_lop` (i : Fin d) : momPoly (d := d) i = (Complex.I / 2) • lop (-1) i
--
--   Formalization note: Lean 4 identifier `BookProof.ModeQuadratic.momPoly_eq_lop`.

-- Generated from ChapterModeQuadraticEsa.lean — theorem BookProof.ModeQuadratic.momPoly_eq_lop
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_a1.hex_4f.Def_ChapterQuadratureEsa
import Definitions.hex_d9.hex_61.Def_ChapterCarlemanTwoStepPromoted
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_dd.hex_b4.Def_ChapterModeQuadraticEsaPromoted
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
open BookProof.HermiteProductBasis
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.ModeQuadratic



open Finset MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.FarisLavine
open BookProof.HyperbolicQuadratic
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteRelative
open BookProof.QuadratureEsa
open BookProof.CarlemanTwoStep
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

theorem BookProof.ModeQuadratic.momPoly_eq_lop (i : Fin d) :
    momPoly (d := d) i = (Complex.I / 2) • lop (-1) i := by sorry
