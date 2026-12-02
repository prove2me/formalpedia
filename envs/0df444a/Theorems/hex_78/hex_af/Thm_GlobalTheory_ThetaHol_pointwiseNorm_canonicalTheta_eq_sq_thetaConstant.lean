-- Prove2me | Theorems.hex_78.hex_af.Thm_GlobalTheory_ThetaHol_pointwiseNorm_canonicalTheta_eq_sq_thetaConstant
-- name    : GlobalTheory.ThetaHol.pointwiseNorm_canonicalTheta_eq_sq_thetaConstant
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:06:35.647755+00:00
-- url     : https://prove2.me/theorems/78af3d16-9af4-5483-8247-8d2bf93a8441
-- title:
--   Theta Hol: pointwise Norm canonical Theta eq sq theta Constant
-- statement:
--   The Theta Hol construction uses the pointwise Norm canonical Theta eq sq theta Constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PointwiseNormCanonicalThetaEqSqThetaConstant.lean#L292-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PointwiseNormCanonicalThetaEqSqThetaConstant.lean#L292-L311

import Mathlib
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_03.hex_a8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivity
import Definitions.hex_58.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormalisedThetaNormInvariant
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_b7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PeriodTorusConstantEqBase
import Definitions.hex_7c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UnimodularSymplecticCoordinatesAndLatticeRank
import Definitions.hex_a2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LatDen
import Definitions.hex_ff.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PointwiseNormCanonicalThetaEqSqThetaConstant
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.I2
open GlobalTheory GlobalTheory.ThetaHol
open Matrix Complex MeasureTheory
open scoped ComplexConjugate Real
open ReciprocityTheory.ChartRestriction.G
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd hermForm)
open GlobalTheory.ThFr GlobalTheory.CanTh
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {X : Data E r} {g : ℕ} {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ}
  (idx : Fin g ≃ X.Ψ × Fin r)

theorem GlobalTheory.ThetaHol.pointwiseNorm_canonicalTheta_eq_sq_thetaConstant (hs : IsSympl X bas) {x : Frame X.Ψ r} (ho : X.IsOrtho x)
    (a b a' b' : Fin g → ℝ) (z : Fin g → ℂ) (hz : hMat X bas idx x *ᵥ z =
      (fun i => (b' i : ℂ)) + tauMat X bas idx x *ᵥ fun i => (a' i : ℂ)) :
    (frameTorus idx hs ho a b).ptN2 1 (canSec X bas idx a b x) (scaleUp X idx z) =
      ‖thetaChar (tauMat X bas idx x) (fun i => ((a + a') i : ℂ)) (fun i => ((b + b') i : ℂ)) 0‖ ^ 2 := by sorry
