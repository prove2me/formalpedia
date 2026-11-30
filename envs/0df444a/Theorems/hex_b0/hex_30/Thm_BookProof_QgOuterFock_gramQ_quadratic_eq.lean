-- Prove2me | Theorems.hex_b0.hex_30.Thm_BookProof_QgOuterFock_gramQ_quadratic_eq
-- name    : BookProof.QgOuterFock.gramQ_quadratic_eq
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T17:51:20.710424+00:00
-- url     : https://prove2.me/theorems/b0302696-7948-4d86-8eab-aad8927949c2
-- title:
--   The Lean 4 theorem `gramQ_quadratic_eq` in the `ChapterQgOuterFockEsa` chapter of the timepiece formalization
-- statement:
--   The Lean 4 theorem `gramQ_quadratic_eq` in the `ChapterQgOuterFockEsa` chapter of the timepiece formalization.
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterQgOuterFockEsa.lean

-- Generated from ChapterQgOuterFockEsa.lean — theorem BookProof.QgOuterFock.gramQ_quadratic_eq
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
import Definitions.hex_58.hex_53.Def_ChapterQuantumGravity3DGauge
import Definitions.hex_81.hex_f7.Def_ChapterQg3DGaugeEsa
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
open BookProof.QgOuterFock

variable {D : ℕ}



open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.YangMillsHermite
open BookProof.FarisLavine
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteRelative
open BookProof.FullQuadratic
open BookProof.QuantumGravity3DGauge
open BookProof.Qg3DGaugeEsa
open BookProof.QgHermiteOscillator
open BookProof.DirectSumEsa
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

theorem BookProof.QgOuterFock.gramQ_quadratic_eq {R : Type*} [Fintype R] (v : R → Fin D → ℝ) :
    ∑ i : Fin D, ∑ j : Fin D, ((gramQ v i j : ℝ) : ℂ)
        • ((X i : MvPolynomial (Fin D) ℂ) * X j)
      = ((1 / 2 : ℝ) : ℂ) • ∑ r : R, linForm (v r) * linForm (v r) := by sorry
