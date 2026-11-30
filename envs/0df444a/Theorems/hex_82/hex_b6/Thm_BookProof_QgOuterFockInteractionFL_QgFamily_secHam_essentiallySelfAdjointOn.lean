-- Prove2me | Theorems.hex_82.hex_b6.Thm_BookProof_QgOuterFockInteractionFL_QgFamily_secHam_essentiallySelfAdjointOn
-- name    : BookProof.QgOuterFockInteractionFL.QgFamily.secHam_essentiallySelfAdjointOn
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-21T12:25:10.973843+00:00
-- url     : https://prove2.me/theorems/82b69d66-3c66-415d-90b0-c51631de9dc1
-- title:
--   `BookProof.QgOuterFockInteractionFL.QgFamily.secHam_essentiallySelfAdjointOn` (n : ℕ) : EssentiallySelfAdjointOn (polyGaussCore (d := n * 84)) (F.secHam n)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgOuterFockInteractionFL`.
--
--   `BookProof.QgOuterFockInteractionFL.QgFamily.secHam_essentiallySelfAdjointOn` (n : ℕ) : EssentiallySelfAdjointOn (polyGaussCore (d := n * 84)) (F.secHam n)
--
--   Formalization note: Lean 4 identifier `BookProof.QgOuterFockInteractionFL.QgFamily.secHam_essentiallySelfAdjointOn`.

-- Generated from ChapterQgOuterFockInteractionFL.lean — theorem BookProof.QgOuterFockInteractionFL.QgFamily.secHam_essentiallySelfAdjointOn
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_15.hex_b3.Def_ChapterQgOuterFockFullFL
import Definitions.hex_81.hex_f7.Def_ChapterQg3DGaugeEsa
import Definitions.hex_58.hex_53.Def_ChapterQuantumGravity3DGauge
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_92.hex_6c.Def_ChapterSqSumFarisLavine
import Mathlib
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
open BookProof.HermiteProductCore
open BookProof.QgOuterFockInteractionFL
open BookProof.QgOuterFockInteractionFL.QgFamily



open Finset MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.QgHermiteOscillator BookProof.FarisLavine
open BookProof.DirectSumEsa
open BookProof.QgOuterFock BookProof.QgOuterFockFL BookProof.QgOuterFockCoreFL
open BookProof.QgOuterFockFullFL
open BookProof.Qg3DGaugeEsa BookProof.QuantumGravity3DGauge
open BookProof.GaussCoreQuadBounds BookProof.SqSumFarisLavine

noncomputable section

variable (F : QgFamily)

theorem BookProof.QgOuterFockInteractionFL.QgFamily.secHam_essentiallySelfAdjointOn (n : ℕ) :
    EssentiallySelfAdjointOn (polyGaussCore (d := n * 84)) (F.secHam n) := by sorry
