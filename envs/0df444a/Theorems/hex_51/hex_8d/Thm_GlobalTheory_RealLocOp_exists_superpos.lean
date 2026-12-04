-- Prove2me | Theorems.hex_51.hex_8d.Thm_GlobalTheory_RealLocOp_exists_superpos
-- name    : GlobalTheory.RealLocOp.exists_superpos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:10:37.840269+00:00
-- url     : https://prove2.me/theorems/518d2a52-2d7f-5e89-bac6-da7379a8a6e6
-- title:
--   Real Loc Op: exists superpos
-- statement:
--   The Real Loc Op construction uses the exists superpos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocalFactorRealPlaceEqHeisenbergIntegralBase.lean#L48-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocalFactorRealPlaceEqHeisenbergIntegralBase.lean#L48-L80

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_fa.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralEqOfNorms
import Definitions.hex_31.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivCompress
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_2f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumProjectorRangeAnnihilatedStatement
import Definitions.hex_35.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEuclideanCoordsHermitianCartanInvolutionStatement
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_15.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_InfAdeleTensorBijective
import Definitions.hex_9e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorVacuumEqSmulBasePointStatement
import Definitions.hex_bf.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergSmoothRapidSuperpositionTranslatesStatement
import Definitions.hex_6a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFactorRealPlaceEqHeisenbergIntegralBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealLocOp
open MeasureTheory Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift
open scoped RealInnerProductSpace Real ContDiff
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {ρ : W → B →L[ℂ] B}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ W] [CompleteSpace B] {J : V ≃ₗᵢ[ℝ] V}

theorem GlobalTheory.RealLocOp.exists_superpos (om : W →L[ℝ] W →L[ℝ] ℝ) (hom : ∀ x, om x x = 0) (hρ : IsHeis (fun x y => om x y) ρ)
    (hJ : ∀ x, J (J x) = -x) (E : V →L[ℝ] W) (hE : ∀ x y, om (E x) (E y) = omJ J x y) {x f₀ : B} (hx : Sm ρ x)
    (h0 : f₀ ≠ 0)
    (hline : ∀ A : B →L[ℂ] B,
      (∀ C : B →L[ℂ] B, (∀ v f, C (ρ (E v) f) = ρ (E v) (C f)) → ∀ f, C (A f) = A (C f)) → Sm ρ (A x) →
      (∀ z, dH ρ (E z) (A x) + I • dH ρ (E (J z)) (A x) = 0) → ∃ c : ℂ, A x = c • f₀) :
    ∃ c : V → ℂ, Continuous c ∧ (∀ n : ℕ, Integrable fun y => ‖y‖ ^ n * ‖c y‖) ∧ x = ∫ u, c u • ρ (E u) f₀ := by sorry
