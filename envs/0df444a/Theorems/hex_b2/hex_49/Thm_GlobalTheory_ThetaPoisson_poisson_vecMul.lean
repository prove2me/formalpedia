-- Prove2me | Theorems.hex_b2.hex_49.Thm_GlobalTheory_ThetaPoisson_poisson_vecMul
-- name    : GlobalTheory.ThetaPoisson.poisson_vecMul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:08:57.339651+00:00
-- url     : https://prove2.me/theorems/b2492b8c-3726-56a2-a1a3-9bd208ea2987
-- title:
--   Theta Poisson: poisson vec Mul
-- statement:
--   The Theta Poisson construction uses the poisson vec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MeasurePreservingToMixedPiSymm.lean#L77-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MeasurePreservingToMixedPiSymm.lean#L77-L90

import Mathlib
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaPoisson
open NumberField MeasureTheory Matrix GroundTheory.Global GroundTheory.Automorphic.GJMatrix GlobalTheory.CuspRep
open GroundTheory.Automorphic.GJGlobal.Modulus
open scoped NumberField.AdeleRing nonZeroDivisors SchwartzMap FourierTransform ContDiff Classical ENNReal
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem GlobalTheory.ThetaPoisson.poisson_vecMul (h : GL (Fin n) 𝔸[K]) {F : (Fin n → 𝔸[K]) → ℂ} (hF : F ∈ schwartzBruhatPi K (Fin n)) :
    Summable (fun ξ : Fin n → K =>
      ‖F ((fun i => algebraMap K 𝔸[K] (ξ i)) ᵥ* (h : Matrix (Fin n) (Fin n) 𝔸[K]))‖) ∧
    Summable (fun ξ : Fin n → K => ‖adelicFourierPi K F
      ((fun i => algebraMap K 𝔸[K] (ξ i)) ᵥ* ((h⁻¹ : GL (Fin n) 𝔸[K]) : Matrix (Fin n) (Fin n) 𝔸[K])ᵀ)‖) ∧
    ∑' ξ : Fin n → K, F ((fun i => algebraMap K 𝔸[K] (ξ i)) ᵥ* (h : Matrix (Fin n) (Fin n) 𝔸[K])) =
      (((IdeleGroup.ideleModule K (Matrix.GeneralLinearGroup.det h) : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑' ξ : Fin n → K, adelicFourierPi K F
          ((fun i => algebraMap K 𝔸[K] (ξ i)) ᵥ* ((h⁻¹ : GL (Fin n) 𝔸[K]) : Matrix (Fin n) (Fin n) 𝔸[K])ᵀ) := by sorry
