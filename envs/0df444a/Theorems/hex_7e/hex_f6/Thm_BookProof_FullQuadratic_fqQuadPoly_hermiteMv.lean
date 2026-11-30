-- Prove2me | Theorems.hex_7e.hex_f6.Thm_BookProof_FullQuadratic_fqQuadPoly_hermiteMv
-- name    : BookProof.FullQuadratic.fqQuadPoly_hermiteMv
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-08T13:48:54.739494+00:00
-- url     : https://prove2.me/theorems/7ef6486d-04ae-46f6-b67d-335aabe3ac20
-- title:
--   `BookProof.FullQuadratic.fqQuadPoly_hermiteMv` (P Q S : Fin d → Fin d → ℝ) (a : Fin d →₀ ℕ) : fqQuadPoly P Q S (hermiteMv a) = ((fqSymbol P Q : ℝ) : ℂ) • hermiteMv a + ∑ i,...
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFullQuadraticEsa`.
--
--   `BookProof.FullQuadratic.fqQuadPoly_hermiteMv` (P Q S : Fin d → Fin d → ℝ) (a : Fin d →₀ ℕ) : fqQuadPoly P Q S (hermiteMv a) = ((fqSymbol P Q : ℝ) : ℂ) • hermiteMv a + ∑ i, ∑ j, (fqAmp P Q S i j • hermiteMv (a + pvec i j) + ((starRingEnd ℂ) (fqAmp P Q S i j) * (a j : ℂ) * (((a - Finsupp.single j 1 : Fin d →₀ ℕ) i : ℕ) : ℂ)) • hermiteMv (a - pvec i j) + (fqExch P Q S i j * (a j : ℂ)) • hermiteMv (shiftm a i j))
--
--   Formalization note: Lean 4 identifier `BookProof.FullQuadratic.fqQuadPoly_hermiteMv`.

-- Generated from ChapterFullQuadraticEsa.lean — theorem BookProof.FullQuadratic.fqQuadPoly_hermiteMv
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_a1.hex_4f.Def_ChapterQuadratureEsa
import Definitions.hex_d9.hex_61.Def_ChapterCarlemanTwoStepPromoted
import Definitions.hex_4e.hex_94.Def_ChapterCarlemanSimplexPromoted
import Definitions.hex_cf.hex_2b.Def_ChapterModeQuadraticEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
open BookProof.HermiteProductCore
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.YangMillsHermite
open BookProof.FullQuadratic
open BookProof.CarlemanSimplex



open Finset MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.FarisLavine
open BookProof.HyperbolicQuadratic
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteRelative
open BookProof.QuadratureEsa
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

theorem BookProof.FullQuadratic.fqQuadPoly_hermiteMv (P Q S : Fin d → Fin d → ℝ) (a : Fin d →₀ ℕ) :
    fqQuadPoly P Q S (hermiteMv a)
      = ((fqSymbol P Q : ℝ) : ℂ) • hermiteMv a
        + ∑ i, ∑ j, (fqAmp P Q S i j • hermiteMv (a + pvec i j)
            + ((starRingEnd ℂ) (fqAmp P Q S i j) * (a j : ℂ)
                * (((a - Finsupp.single j 1 : Fin d →₀ ℕ) i : ℕ) : ℂ))
                  • hermiteMv (a - pvec i j)
            + (fqExch P Q S i j * (a j : ℂ)) • hermiteMv (shiftm a i j)) := by sorry
