-- Prove2me | Theorems.hex_4f.hex_0b.Thm_BookProof_QgOuterFockFullFL_qgSectorExt_rel
-- name    : BookProof.QgOuterFockFullFL.qgSectorExt_rel
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-18T13:54:37.661386+00:00
-- url     : https://prove2.me/theorems/4f0b0b7f-4361-4b9a-a47e-3eb9d96a8b88
-- title:
--   `BookProof.QgOuterFockFullFL.qgSectorExt_rel` : ∀ (n : ℕ) (u : (harmFried (n * 84)).dom), ‖qgSectorExt n u‖ ≤ qgFLK * ‖(harmFried (n * 84)).op u + (u : L2d (n * 84))‖
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgOuterFockFullFL`.
--
--   `BookProof.QgOuterFockFullFL.qgSectorExt_rel` : ∀ (n : ℕ) (u : (harmFried (n * 84)).dom), ‖qgSectorExt n u‖ ≤ qgFLK * ‖(harmFried (n * 84)).op u + (u : L2d (n * 84))‖
--
--   Formalization note: Lean 4 identifier `BookProof.QgOuterFockFullFL.qgSectorExt_rel`.

-- Generated from ChapterQgOuterFockFullFL.lean — theorem BookProof.QgOuterFockFullFL.qgSectorExt_rel
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_81.hex_f7.Def_ChapterQg3DGaugeEsa
import Definitions.hex_58.hex_53.Def_ChapterQuantumGravity3DGauge
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_92.hex_6c.Def_ChapterSqSumFarisLavine
import Mathlib
import Definitions.hex_15.hex_b3.Def_ChapterQgOuterFockFullFL
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
open BookProof.HermiteProductCore
open BookProof.QgOuterFockFL
open BookProof.QgOuterFockFullFL



open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs
open BookProof.QgHermiteOscillator BookProof.FarisLavine
open BookProof.QgOuterFock BookProof.QgOuterFockFL BookProof.QgOuterFockCoreFL
open BookProof.Qg3DGaugeEsa BookProof.QuantumGravity3DGauge
open BookProof.GaussCoreQuadBounds BookProof.SqSumFarisLavine
open Filter Topology

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem BookProof.QgOuterFockFullFL.qgSectorExt_rel : ∀ (n : ℕ) (u : (harmFried (n * 84)).dom),
    ‖qgSectorExt n u‖ ≤ qgFLK * ‖(harmFried (n * 84)).op u + (u : L2d (n * 84))‖ := by sorry
