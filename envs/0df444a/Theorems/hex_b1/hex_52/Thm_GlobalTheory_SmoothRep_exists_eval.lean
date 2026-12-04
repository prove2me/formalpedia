-- Prove2me | Theorems.hex_b1.hex_52.Thm_GlobalTheory_SmoothRep_exists_eval
-- name    : GlobalTheory.SmoothRep.exists_eval
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:17:39.0196+00:00
-- url     : https://prove2.me/theorems/b1528cf2-043e-5d6a-bc8c-4d32b84cc74c
-- title:
--   Smooth Rep: exists eval
-- statement:
--   The Smooth Rep construction uses the exists eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothVectorAutomorphicDerivatives.lean#L76-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothVectorAutomorphicDerivatives.lean#L76-L151

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_8a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyIntegrableRep
import Definitions.hex_7b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedAutomorphicHasRepresentative
import Definitions.hex_d0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSobolevInequalityAdelicUnitary
import Definitions.hex_2e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NcardRationalPointsTranslatedCompactLePowStatement
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_bd.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentativeParametricIntegralContinuousFamilyStatement
import Definitions.hex_4c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousRepresentativeAverageStatement
import Definitions.hex_39.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFixedAverageApproxOfSubgroupFixedStatement
import Definitions.hex_20.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvaluationExtensionClosureRepresentativesStatement
import Definitions.hex_e1.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSumIntegralCubeDerivativesStatement
import Definitions.hex_38.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAlongCurveProductsStableStatement
import Definitions.hex_6e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainL2BoundStatement
import Definitions.hex_bd.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorAutomorphicDerivatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SmoothRep
open MeasureTheory GlobalTheory.LocRep
open scoped ContDiff Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {ι : K → G → ℂ}
  {ρ : G →* (K →L[ℂ] K)}

theorem GlobalTheory.SmoothRep.exists_eval [μ.IsMulRightInvariant]
    (hloc : ∀ C, IsCompact C → ∃ M : ℝ, ∀ v, IntegrableOn (ι v) C μ ∧ ∫ x in C, ‖ι v x‖ ∂μ ≤ M * ‖v‖)
    (hlin : ∀ (a : ℂ) v w, ι (a • v + w) =ᵐ[μ] fun x => a * ι v x + ι w x) (hiso : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (hρ : ∀ v, Continuous fun g => ρ g v) (htr : ∀ g v, ι (ρ g v) =ᵐ[μ] fun x => ι v (x * g))
    {H U : Subgroup G} (hU : IsOpen (U : Set G)) (hH : ∀ y ∈ U, ∀ k ∈ H, y⁻¹ * k * y ∈ H)
    {N : ℕ} {Θ : (Fin N → ℝ) → G} (hΘ : Continuous Θ) {Q : Set (Fin N → ℝ)} (hQ : IsCompact Q) {Ω : Set G}
    (hΩ : IsCompact Ω) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ f : G → ℝ, Continuous f → (∀ g, 0 ≤ f g) → (∀ k ∈ H, ∀ g, f (g * k) = f g) →
      ∫ t in Q, f (Θ t) ≤ C * ∫ x in Ω, f x ∂μ)
    {κ : (Fin N → ℝ) → ℂ} (hκ : Continuous κ) :
    ∃ Λ : G → (K →L[ℂ] ℂ), ∀ v, (∀ k ∈ H, ρ k v = v) →
      (Continuous fun x => Λ x v) ∧ ι (∫ t in Q, κ t • ρ (Θ t) v) =ᵐ[μ] fun x => Λ x v := by sorry
