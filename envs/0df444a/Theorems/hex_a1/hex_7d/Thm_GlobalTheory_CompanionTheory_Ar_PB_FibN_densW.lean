-- Prove2me | Theorems.hex_a1.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibN_densW
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FibN.densW
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:56:43.161878+00:00
-- url     : https://prove2.me/theorems/a17dde84-0aea-52a2-a066-8b38b50f29e0
-- title:
--   Fib N: dens W
-- statement:
--   The Fib N construction uses the dens W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogSineMongeAmpereNormalized.lean#L29-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogSineMongeAmpereNormalized.lean#L29-L71

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_e2.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreFubini
import Definitions.hex_d0.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SphereMeasureStereographicIntegralStatement
import Definitions.hex_35.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_XiPotentialHessianDecompositionStatement
import Definitions.hex_8b.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDiscriminantCofactorExpansionStatement
import Definitions.hex_89.hex_54.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EvalW
import Definitions.hex_2c.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDiscriminantLinearFunctionalStatement
import Definitions.hex_a0.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDiscriminantTwoRowExpansionStatement
import Definitions.hex_fd.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDiscriminantOneRowExpansionStatement
import Definitions.hex_77.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WordCoefficientSecondDerivativeStatement
import Definitions.hex_49.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RowProductFirstDerivativeStatement
import Definitions.hex_5b.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ComplexHessianTwoPointCombinationStatement
import Definitions.hex_ba.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ComplexHessianBlockCombinationStatement
import Definitions.hex_e0.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SpherePairLogSineMomentStatement
import Definitions.hex_a0.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SphereMomentPowerStatement
import Definitions.hex_3f.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogSineMongeAmpereNormalized
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open ReciprocityTheory.ChartRestriction.G.AI GroundTheory.Heights₂.Heights.Inter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FibN
noncomputable section

theorem GlobalTheory.CompanionTheory.Ar.PB.FibN.densW (d k i : ℕ) (hi : i < k) (hkd : 2 * k ≤ d + 2) (T : Fin 3 → Matrix (Fin d) (Fin d) ℂ)
    (H : Matrix (Fin d) (Fin d) ℂ) (L : MvPolynomial (Option (Fin 3)) ℝ →ₗ[ℝ] ℂ)
    (hL : ∀ (c : Fin d → Fin 3 → ℝ) (v : Fin d → ℝ),
      (d.factorial : ℂ) * mdisc (fun t => (∑ i, ((c t i : ℝ) : ℂ) • T i) + ((v t : ℝ) : ℂ) • H) =
        L (∏ t, (lin4 (c t) + C (v t) * X none)))
    (f : (Fin (d + 1) → ℂ) → ℝ) (α : (Fin d → ℂ) → ℝ) (y : Fin d → ℂ)
    (hfc : ∀ a : ℂ, ContDiffAt ℝ 2 f (Fin.cons a y)) (hα : ContDiffAt ℝ 2 α y)
    (hfh : ∀ a : ℂ, hessC f (Fin.cons a y) = blk (-(wS a : ℂ)) (∑ j, ((nS a j : ℝ) : ℂ) • T j))
    (hH : H = hessC α y) (φ : Fin (d + 2) → (Fin (d + 2) → ℂ) → ℝ)
    (hφ : ∀ r z, φ r z =
      (if (r : ℕ) < 2 * k then DiagonalFibreFubini.wordCoef i r else 0 : Fin 2 → ℝ) 0 *
          f (Fin.cons (z 0) (Fin.tail (Fin.tail z))) +
        (if (r : ℕ) < 2 * k then DiagonalFibreFubini.wordCoef i r else 0 : Fin 2 → ℝ) 1 *
          f (Fin.cons (z 1) (Fin.tail (Fin.tail z))) +
        (if (r : ℕ) < 2 * k then (0 : ℝ) else 1) * α (Fin.tail (Fin.tail z)))
    (p₀ p₁ : ℂ) :
    maDens φ (Fin.cons p₀ (Fin.cons p₁ y)) = (2 / Real.pi) ^ (d + 2) * (wS p₀ * wS p₁ *
      (L (rename some (aeval ![lin3 (nS p₀), lin3 (nS p₁)]
        (pderiv 0 (pderiv 1 (wwLinProd k (DiagonalFibreFubini.wordCoef i))))) *
          X none ^ (d + 2 - 2 * k))).re) := by sorry
