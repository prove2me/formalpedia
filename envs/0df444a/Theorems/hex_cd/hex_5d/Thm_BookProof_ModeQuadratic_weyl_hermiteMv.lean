-- Prove2me | Theorems.hex_cd.hex_5d.Thm_BookProof_ModeQuadratic_weyl_hermiteMv
-- name    : BookProof.ModeQuadratic.weyl_hermiteMv
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T12:36:08.608729+00:00
-- url     : https://prove2.me/theorems/cd5d8263-747d-42e0-9191-944e661b2a6a
-- title:
--   `BookProof.ModeQuadratic.weyl_hermiteMv` (t t' : ℂ) (i : Fin d) (a : Fin d →₀ ℕ) : BookProof.YangMillsHermite.weylProd (lop t i) (lop t' i) (hermiteMv a) = hermiteMv (a + Finsupp.s
-- statement:
--   Prove the following Lean 4 theorem from `ChapterModeQuadraticEsa`.
--
--   `BookProof.ModeQuadratic.weyl_hermiteMv` (t t' : ℂ) (i : Fin d) (a : Fin d →₀ ℕ) : BookProof.YangMillsHermite.weylProd (lop t i) (lop t' i) (hermiteMv a) = hermiteMv (a + Finsupp.single i 2) + (((t + t') * ((a i : ℂ) + 1) + (t + t') * (a i : ℂ)) / 2) • hermiteMv a + (t * t' * (a i : ℂ) * (((a i - 1 : ℕ) : ℂ))) • hermiteMv (a - Finsupp.single i 2)
--
--   Formalization note: Lean 4 identifier `BookProof.ModeQuadratic.weyl_hermiteMv`.

-- Generated from ChapterModeQuadraticEsa.lean — theorem BookProof.ModeQuadratic.weyl_hermiteMv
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
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
open BookProof.HermiteProductCore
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

theorem BookProof.ModeQuadratic.weyl_hermiteMv (t t' : ℂ) (i : Fin d) (a : Fin d →₀ ℕ) :
    BookProof.YangMillsHermite.weylProd (lop t i) (lop t' i) (hermiteMv a)
      = hermiteMv (a + Finsupp.single i 2)
        + (((t + t') * ((a i : ℂ) + 1) + (t + t') * (a i : ℂ)) / 2) • hermiteMv a
        + (t * t' * (a i : ℂ) * (((a i - 1 : ℕ) : ℂ))) • hermiteMv (a - Finsupp.single i 2) := by sorry
