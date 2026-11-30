-- Prove2me | Theorems.hex_cb.hex_a2.Thm_BookProof_ModeQuadratic_mqOp_hermiteCore
-- name    : BookProof.ModeQuadratic.mqOp_hermiteCore
-- status  : Open
-- author  : @leonardopedro
-- created : 2026-11-08T12:38:20.232947+00:00
-- url     : https://prove2.me/theorems/cba2b446-bbfd-4af9-b66d-7f0e850677e5
-- title:
--   `BookProof.ModeQuadratic.mqOp_hermiteCore` (p q s b b' : Fin d → ℝ) (a : Fin d →₀ ℕ) : mqOp p q s b b' (hermiteCore a) = ((mqSymbol p q a : ℝ) : ℂ) • hermiteMvLp a + (∑ i, ((mqAmp
-- statement:
--   Prove the following Lean 4 theorem from `ChapterModeQuadraticEsa`.
--
--   `BookProof.ModeQuadratic.mqOp_hermiteCore` (p q s b b' : Fin d → ℝ) (a : Fin d →₀ ℕ) : mqOp p q s b b' (hermiteCore a) = ((mqSymbol p q a : ℝ) : ℂ) • hermiteMvLp a + (∑ i, ((mqAmp p q s i * ((rc2 a i : ℝ) : ℂ)) • hermiteMvLp (a + Finsupp.single i 2) + ((starRingEnd ℂ) (mqAmp p q s i) * ((lc2 a i : ℝ) : ℂ)) • hermiteMvLp (a - Finsupp.single i 2))) + ∑ i, ((foAmp b b' i * ((Real.sqrt ((a i : ℝ) + 1) : ℝ) : ℂ)) • hermiteMvLp (a + Finsupp.single i 1) + ((starRingEnd ℂ) (foAmp b b' i) * ((Real.sqrt ((a i : ℝ)) : ℝ) : ℂ)) • hermiteMvLp (a - Finsupp.single i 1))
--
--   Formalization note: Lean 4 identifier `BookProof.ModeQuadratic.mqOp_hermiteCore`.

-- Generated from ChapterModeQuadraticEsa.lean — theorem BookProof.ModeQuadratic.mqOp_hermiteCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_a1.hex_4f.Def_ChapterQuadratureEsa
import Definitions.hex_d9.hex_61.Def_ChapterCarlemanTwoStepPromoted
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_dd.hex_b4.Def_ChapterModeQuadraticEsaPromoted
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
open BookProof.HermiteProductBasis
open BookProof.HermiteProductCore
open BookProof.HermiteRelative
open BookProof.NavierStokesFlow.DifferentialL2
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

theorem BookProof.ModeQuadratic.mqOp_hermiteCore (p q s b b' : Fin d → ℝ) (a : Fin d →₀ ℕ) :
    mqOp p q s b b' (hermiteCore a)
      = ((mqSymbol p q a : ℝ) : ℂ) • hermiteMvLp a
        + (∑ i, ((mqAmp p q s i * ((rc2 a i : ℝ) : ℂ))
                    • hermiteMvLp (a + Finsupp.single i 2)
                + ((starRingEnd ℂ) (mqAmp p q s i) * ((lc2 a i : ℝ) : ℂ))
                    • hermiteMvLp (a - Finsupp.single i 2)))
        + ∑ i, ((foAmp b b' i * ((Real.sqrt ((a i : ℝ) + 1) : ℝ) : ℂ))
                  • hermiteMvLp (a + Finsupp.single i 1)
                + ((starRingEnd ℂ) (foAmp b b' i) * ((Real.sqrt ((a i : ℝ)) : ℝ) : ℂ))
                  • hermiteMvLp (a - Finsupp.single i 1)) := by sorry
