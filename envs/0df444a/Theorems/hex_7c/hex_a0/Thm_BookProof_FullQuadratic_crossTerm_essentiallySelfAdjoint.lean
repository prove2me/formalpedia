-- Prove2me | Theorems.hex_7c.hex_a0.Thm_BookProof_FullQuadratic_crossTerm_essentiallySelfAdjoint
-- name    : BookProof.FullQuadratic.crossTerm_essentiallySelfAdjoint
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T12:31:25.592124+00:00
-- url     : https://prove2.me/theorems/7ca08f2e-3419-4173-8678-55ca753e722d
-- title:
--   `BookProof.FullQuadratic.crossTerm_essentiallySelfAdjoint` (S : Fin d → Fin d → ℝ) : EssentiallySelfAdjointOn (polyGaussCore (d := d)) (fqOp 0 0 S 0 0)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFullQuadraticEsa`.
--
--   `BookProof.FullQuadratic.crossTerm_essentiallySelfAdjoint` (S : Fin d → Fin d → ℝ) : EssentiallySelfAdjointOn (polyGaussCore (d := d)) (fqOp 0 0 S 0 0)
--
--   Formalization note: Lean 4 identifier `BookProof.FullQuadratic.crossTerm_essentiallySelfAdjoint`.

-- Generated from ChapterFullQuadraticEsa.lean — theorem BookProof.FullQuadratic.crossTerm_essentiallySelfAdjoint
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_a1.hex_4f.Def_ChapterQuadratureEsa
import Definitions.hex_d9.hex_61.Def_ChapterCarlemanTwoStepPromoted
import Definitions.hex_4e.hex_94.Def_ChapterCarlemanSimplexPromoted
import Definitions.hex_dd.hex_b4.Def_ChapterModeQuadraticEsaPromoted
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
open BookProof.HermiteProductCore
open BookProof.FullQuadratic



open Finset MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.FarisLavine
open BookProof.HyperbolicQuadratic
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteRelative
open BookProof.QuadratureEsa
open BookProof.CarlemanTwoStep
open BookProof.CarlemanSimplex
open BookProof.ModeQuadratic
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

theorem BookProof.FullQuadratic.crossTerm_essentiallySelfAdjoint (S : Fin d → Fin d → ℝ) :
    EssentiallySelfAdjointOn (polyGaussCore (d := d)) (fqOp 0 0 S 0 0) := by sorry
