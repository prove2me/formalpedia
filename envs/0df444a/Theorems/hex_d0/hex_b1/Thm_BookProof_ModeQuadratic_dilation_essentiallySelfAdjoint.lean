-- Prove2me | Theorems.hex_d0.hex_b1.Thm_BookProof_ModeQuadratic_dilation_essentiallySelfAdjoint
-- name    : BookProof.ModeQuadratic.dilation_essentiallySelfAdjoint
-- status  : Open
-- author  : @leonardopedro
-- created : 2026-11-08T12:39:35.850359+00:00
-- url     : https://prove2.me/theorems/d0b1bb55-4354-477d-85f0-514688a80d8b
-- title:
--   `BookProof.ModeQuadratic.dilation_essentiallySelfAdjoint` : EssentiallySelfAdjointOn (polyGaussCore (d := d)) (mqOp 0 0 1 0 0)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterModeQuadraticEsa`.
--
--   `BookProof.ModeQuadratic.dilation_essentiallySelfAdjoint` : EssentiallySelfAdjointOn (polyGaussCore (d := d)) (mqOp 0 0 1 0 0)
--
--   Formalization note: Lean 4 identifier `BookProof.ModeQuadratic.dilation_essentiallySelfAdjoint`.

-- Generated from ChapterModeQuadraticEsa.lean — theorem BookProof.ModeQuadratic.dilation_essentiallySelfAdjoint
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_a1.hex_4f.Def_ChapterQuadratureEsa
import Definitions.hex_d9.hex_61.Def_ChapterCarlemanTwoStepPromoted
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_dd.hex_b4.Def_ChapterModeQuadraticEsaPromoted
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
open BookProof.HermiteProductCore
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

theorem BookProof.ModeQuadratic.dilation_essentiallySelfAdjoint :
    EssentiallySelfAdjointOn (polyGaussCore (d := d)) (mqOp 0 0 1 0 0) := by sorry
