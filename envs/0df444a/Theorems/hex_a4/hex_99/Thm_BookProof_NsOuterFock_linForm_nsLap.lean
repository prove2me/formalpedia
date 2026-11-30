-- Prove2me | Theorems.hex_a4.hex_99.Thm_BookProof_NsOuterFock_linForm_nsLap
-- name    : BookProof.NsOuterFock.linForm_nsLap
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-27T05:29:49.949737+00:00
-- url     : https://prove2.me/theorems/a4994ffe-46d1-46a0-b594-38f18f7beaba
-- title:
--   `BookProof.NsOuterFock.linForm_nsLap` {n : ℕ} (p : Fin n) (i : Fin 3) (hne : nextPart p ≠ p) : linForm (nsVec bv nu lam mu gg n (p, locL i)) = ((mu : ℝ) : ℂ) • (X (coordOf p (locL
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNsOuterFockFarisLavine`.
--
--   `BookProof.NsOuterFock.linForm_nsLap` {n : ℕ} (p : Fin n) (i : Fin 3) (hne : nextPart p ≠ p) : linForm (nsVec bv nu lam mu gg n (p, locL i)) = ((mu : ℝ) : ℂ) • (X (coordOf p (locL i)) + (∑ j : Fin 3, X (coordOf p (locD i j))) - ∑ j : Fin 3, X (coordOf (nextPart p) (locD i j)))
--
--   Formalization note: Lean 4 identifier `BookProof.NsOuterFock.linForm_nsLap`.

-- Generated from ChapterNsOuterFockFarisLavine.lean — theorem BookProof.NsOuterFock.linForm_nsLap
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Definitions.hex_2c.hex_3a.Def_ChapterSqSumOuterFamily
import Mathlib
import Definitions.hex_98.hex_73.Def_ChapterNsOuterFockFarisLavine
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_16.hex_45.Def_ChapterLeafGaps
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
open BookProof.QgOuterFock



open Finset MvPolynomial
open BookProof.FarisLavine BookProof.DirectSumEsa
open BookProof.HermiteProductCore BookProof.QgHermiteOscillator
open BookProof.QgOuterFock BookProof.QgOuterFockFL
open BookProof.QgOuterFockInteractionFL

noncomputable section

variable (bv : Fin 3 → ℝ) (nu lam mu gg : ℝ)

theorem BookProof.NsOuterFock.linForm_nsLap {n : ℕ} (p : Fin n) (i : Fin 3) (hne : nextPart p ≠ p) :
    linForm (nsVec bv nu lam mu gg n (p, locL i))
      = ((mu : ℝ) : ℂ) • (X (coordOf p (locL i)) + (∑ j : Fin 3, X (coordOf p (locD i j)))
          - ∑ j : Fin 3, X (coordOf (nextPart p) (locD i j))) := by sorry
