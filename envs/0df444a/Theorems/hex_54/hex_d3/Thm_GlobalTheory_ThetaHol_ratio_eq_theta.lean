-- Prove2me | Theorems.hex_54.hex_d3.Thm_GlobalTheory_ThetaHol_ratio_eq_theta
-- name    : GlobalTheory.ThetaHol.ratio_eq_theta
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:06:23.200151+00:00
-- url     : https://prove2.me/theorems/54d352cb-3cce-5893-a2c1-d72642f2bb09
-- title:
--   Theta Hol: ratio eq theta
-- statement:
--   The Theta Hol construction uses the ratio eq theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PointwiseNormCanonicalThetaEqSqThetaConstant.lean#L456-L488
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PointwiseNormCanonicalThetaEqSqThetaConstant.lean#L456-L488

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : DataX E r} {g : ℕ}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ}

theorem GlobalTheory.ThetaHol.ratio_eq_theta (idx : Fin g ≃ X.Ψ × Fin r) (hs : IsSympl X.toData bas) {x : Frame X.Ψ r}
    (A : TorusAt X.toData x) {a b : Fin g → ℝ}
    (hab : ∀ m, canMult a b (fun i => m (.inl i)) (fun i => m (.inr i)) = A.T.eps (A.φ (bas m)))
    (v : Fin r → E) (a' b' : Fin g → ℝ)
    (hv : hMat X.toData bas idx (adapted A) *ᵥ (per X.toData (adapted A) v ∘ idx) =
      (fun i => (b' i : ℂ)) + tauMat X.toData bas idx (adapted A) *ᵥ fun i => (a' i : ℂ)) :
    A.T.ptN2 1 A.s (fun _ => A.φ v) / A.T.l2 1 A.s =
      √(2 ^ g / ∏ τ, X.c τ ^ r) * ‖thetaChar (tauMat X.toData bas idx (adapted A))
        (fun i => ((a + a') i : ℂ)) (fun i => ((b + b') i : ℂ)) 0‖ ^ 2 *
        ‖(hMat X.toData bas idx (adapted A)).det‖ := by sorry
