-- Prove2me | Theorems.hex_73.hex_3c.Thm_BookProof_ModeQuadratic_polySym_mqPoly
-- name    : BookProof.ModeQuadratic.polySym_mqPoly
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T12:35:51.131777+00:00
-- url     : https://prove2.me/theorems/733ca1aa-a447-41ba-a4a1-5b210b7de544
-- title:
--   `BookProof.ModeQuadratic.polySym_mqPoly` (p q s b b' : Fin d → ℝ) : BookProof.YangMillsHermite.PolySym (mqPoly p q s b b')
-- statement:
--   Prove the following Lean 4 theorem from `ChapterModeQuadraticEsa`.
--
--   `BookProof.ModeQuadratic.polySym_mqPoly` (p q s b b' : Fin d → ℝ) : BookProof.YangMillsHermite.PolySym (mqPoly p q s b b')
--
--   Formalization note: Lean 4 identifier `BookProof.ModeQuadratic.polySym_mqPoly`.

-- Generated from ChapterModeQuadraticEsa.lean — theorem BookProof.ModeQuadratic.polySym_mqPoly
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_a1.hex_4f.Def_ChapterQuadratureEsa
import Definitions.hex_d9.hex_61.Def_ChapterCarlemanTwoStepPromoted
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_dd.hex_b4.Def_ChapterModeQuadraticEsaPromoted
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_9d.hex_97.Def_ChapterSirkFinitePrecision
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_9d.hex_97.Def_ChapterSirkFinitePrecision
open BookProof.HermiteRelative
open BookProof.SirkFinitePrecision
open BookProof.SirkFinitePrecision.CertInterval
open BookProof.YangMillsHermite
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

theorem BookProof.ModeQuadratic.polySym_mqPoly (p q s b b' : Fin d → ℝ) :
    BookProof.YangMillsHermite.PolySym (mqPoly p q s b b') := by sorry
