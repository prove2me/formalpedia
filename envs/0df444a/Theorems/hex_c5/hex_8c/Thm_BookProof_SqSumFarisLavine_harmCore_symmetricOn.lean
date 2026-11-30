-- Prove2me | Theorems.hex_c5.hex_8c.Thm_BookProof_SqSumFarisLavine_harmCore_symmetricOn
-- name    : BookProof.SqSumFarisLavine.harmCore_symmetricOn
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-02T09:13:09.124691+00:00
-- url     : https://prove2.me/theorems/c58c2bc2-d435-4efc-b83c-ee1e1990f057
-- title:
--   The Lean 4 theorem `harmCore_symmetricOn` in the `ChapterSqSumFarisLavine` chapter of the timepiece formalization
-- statement:
--   The Lean 4 theorem `harmCore_symmetricOn` in the `ChapterSqSumFarisLavine` chapter of the timepiece formalization.
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterSqSumFarisLavine.lean

-- Generated from ChapterSqSumFarisLavine.lean — theorem BookProof.SqSumFarisLavine.harmCore_symmetricOn
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_b6.hex_5e.Def_ChapterHermiteQuadraticEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Mathlib
import Definitions.hex_92.hex_6c.Def_ChapterSqSumFarisLavine
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
open BookProof.HermiteProductCore
open BookProof.QgHermiteOscillator
open BookProof.SqSumFarisLavine

variable {D : ℕ} {R : Type*} [Fintype R]



open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs
open BookProof.QgHermiteOscillator BookProof.FarisLavine
open BookProof.HermiteQuadraticEsa
open BookProof.QgOuterFock
open BookProof.GaussCoreQuadBounds

noncomputable section

theorem BookProof.SqSumFarisLavine.harmCore_symmetricOn : SymmetricOn (polyGaussCore (d := D)) (harmCore (d := D)) := by sorry
