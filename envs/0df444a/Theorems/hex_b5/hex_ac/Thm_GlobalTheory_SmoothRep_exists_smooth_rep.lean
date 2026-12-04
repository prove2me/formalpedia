-- Prove2me | Theorems.hex_b5.hex_ac.Thm_GlobalTheory_SmoothRep_exists_smooth_rep
-- name    : GlobalTheory.SmoothRep.exists_smooth_rep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:32:03.367526+00:00
-- url     : https://prove2.me/theorems/b5ac0bfa-ee4f-4744-81d4-18d26e9912ca
-- title:
--   Smooth Rep: exists smooth rep
-- statement:
--   The Smooth Rep construction uses the exists smooth rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothVectorAutomorphicDerivatives.lean#L165-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothVectorAutomorphicDerivatives.lean#L165-L235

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
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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

theorem GlobalTheory.SmoothRep.exists_smooth_rep [μ.IsMulRightInvariant]
    (hloc : ∀ C, IsCompact C → ∃ M : ℝ, ∀ v, IntegrableOn (ι v) C μ ∧ ∫ x in C, ‖ι v x‖ ∂μ ≤ M * ‖v‖)
    (hlin : ∀ (a : ℂ) v w, ι (a • v + w) =ᵐ[μ] fun x => a * ι v x + ι w x) (hiso : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (hρ : ∀ v, Continuous fun g => ρ g v) (htr : ∀ g v, ι (ρ g v) =ᵐ[μ] fun x => ι v (x * g))
    {H U : Subgroup G} (hU : IsOpen (U : Set G)) (hH : ∀ y ∈ U, ∀ k ∈ H, y⁻¹ * k * y ∈ H)
    {P : Type} {A : Set P} {e : P → ℝ → G}
    (he : ∀ p ∈ A, Continuous (e p) ∧ e p 0 = 1 ∧ ∀ a b, e p (a + b) = e p a * e p b)
    (hcomm : ∀ p t, ∀ k ∈ H, e p t * k = k * e p t)
    {N : ℕ} {qs : Fin N → P} (hq : ∀ i, qs i ∈ A) {s : ℝ} (hs : 0 < s)
    (hΘ : Continuous fun t : Fin N → ℝ => (List.ofFn fun i => e (qs i) (t i)).prod) {Ω : Set G}
    (hΩ : IsCompact Ω) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ f : G → ℝ, Continuous f → (∀ g, 0 ≤ f g) → (∀ k ∈ H, ∀ g, f (g * k) = f g) →
      ∫ t in Set.pi Set.univ (fun _ : Fin N => Set.Icc (0 : ℝ) s), f (List.ofFn fun i => e (qs i) (t i)).prod ≤
        C * ∫ x in Ω, f x ∂μ) :
    ∃ R : K → G → ℂ, ∀ v, Sm ρ A e v → (∀ k ∈ H, ρ k v = v) → Continuous (R v) ∧ ι v =ᵐ[μ] R v ∧
      (∀ (k : ℕ) (ps : Fin k → P), (∀ i, ps i ∈ A) → ∀ g,
        ContDiff ℝ ∞ fun t : Fin k → ℝ => R v (g * (List.ofFn fun i => e (ps i) (t i)).prod)) ∧
      ∀ p ∈ A, Sm ρ A e (deriv (fun r : ℝ => ρ (e p r) v) 0) ∧
        (∀ k ∈ H, ρ k (deriv (fun r : ℝ => ρ (e p r) v) 0) = deriv (fun r : ℝ => ρ (e p r) v) 0) ∧
        ∀ x, HasDerivAt (fun t : ℝ => R v (x * e p t)) (R (deriv (fun r : ℝ => ρ (e p r) v) 0) x) 0 := by sorry
