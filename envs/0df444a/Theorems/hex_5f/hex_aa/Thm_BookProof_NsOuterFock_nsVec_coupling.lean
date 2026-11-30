-- Prove2me | Theorems.hex_5f.hex_aa.Thm_BookProof_NsOuterFock_nsVec_coupling
-- name    : BookProof.NsOuterFock.nsVec_coupling
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-27T05:27:52.824775+00:00
-- url     : https://prove2.me/theorems/5faa7c1c-afbf-4d76-9c60-27c091f8f3b2
-- title:
--   `BookProof.NsOuterFock.nsVec_coupling` {n : ℕ} (p : Fin n) (i j : Fin 3) (hne : nextPart p ≠ p) : nsVec bv nu lam mu gg n (p, locD i j) (coordOf (nextPart p) (locU i)) = -lam
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNsOuterFockFarisLavine`.
--
--   `BookProof.NsOuterFock.nsVec_coupling` {n : ℕ} (p : Fin n) (i j : Fin 3) (hne : nextPart p ≠ p) : nsVec bv nu lam mu gg n (p, locD i j) (coordOf (nextPart p) (locU i)) = -lam
--
--   Formalization note: Lean 4 identifier `BookProof.NsOuterFock.nsVec_coupling`.

-- Generated from ChapterNsOuterFockFarisLavine.lean — theorem BookProof.NsOuterFock.nsVec_coupling
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Definitions.hex_2c.hex_3a.Def_ChapterSqSumOuterFamily
import Mathlib
import Definitions.hex_98.hex_73.Def_ChapterNsOuterFockFarisLavine
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_16.hex_45.Def_ChapterLeafGaps
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa



open Finset MvPolynomial
open BookProof.FarisLavine BookProof.DirectSumEsa
open BookProof.HermiteProductCore BookProof.QgHermiteOscillator
open BookProof.QgOuterFock BookProof.QgOuterFockFL
open BookProof.QgOuterFockInteractionFL

noncomputable section

variable (bv : Fin 3 → ℝ) (nu lam mu gg : ℝ)

theorem BookProof.NsOuterFock.nsVec_coupling {n : ℕ} (p : Fin n) (i j : Fin 3) (hne : nextPart p ≠ p) :
    nsVec bv nu lam mu gg n (p, locD i j) (coordOf (nextPart p) (locU i)) = -lam := by sorry
