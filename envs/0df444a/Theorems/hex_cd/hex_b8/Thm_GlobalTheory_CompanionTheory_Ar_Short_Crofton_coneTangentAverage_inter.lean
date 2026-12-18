-- Prove2me | Theorems.hex_cd.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_coneTangentAverage_inter
-- name    : GlobalTheory.CompanionTheory.Ar.Short.Crofton.coneTangentAverage_inter
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:20:06.793488+00:00
-- url     : https://prove2.me/theorems/cdb8301e-b5f8-528a-8a6b-f38a02a8afdf
-- title:
--   Crofton: cone Tangent Average inter
-- statement:
--   The Crofton construction uses the cone Tangent Average inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GaussianProjectionBallIndicator.lean#L13-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/GaussianProjectionBallIndicator.lean#L13-L82

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_bd.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianProjectionBallIndicator
import Theorems.hex_4f.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_IsConeSetB_indicator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix
open scoped ENNReal
noncomputable section

theorem GlobalTheory.CompanionTheory.Ar.Short.Crofton.coneTangentAverage_inter (n m : ℕ) (h : HermNorm n) (J : Ideal (MvPolynomial (Fin n) ℂ))
    (hJ : IsProjPrime J) (hm : 0 < m) (hmn : m ≤ n)
    (hfib : ∀ᵐ π : Fin m → Fin n → ℂ, ∀ᵐ w : EuclideanSpace ℂ (Fin m), fibreCount h J π w ≠ ⊤)
    (A : Set (EuclideanSpace ℂ (Fin n))) (hA : MeasurableSet A) :
    ∫⁻ π : Fin m → Fin n → ℂ, matGauss π *
        ∫⁻ y in coneSet h J ∩ A,
          (Metric.ball (0 : EuclideanSpace ℂ (Fin m)) 1).indicator 1 (linProj π y) *
            ENNReal.ofReal (coneJac h J π y) ∂(Measure.hausdorffMeasure ((2 * m : ℕ) : ℝ)) =
      ∫⁻ y in coneSet h J ∩ A, tangentGaussProfile n m ‖y‖
        ∂(Measure.hausdorffMeasure ((2 * m : ℕ) : ℝ)) := by sorry
