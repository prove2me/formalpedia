-- Prove2me | Theorems.hex_c9.hex_3d.Thm_GlobalTheory_ClosedSubgroupCovol_domains_and_covolume
-- name    : GlobalTheory.ClosedSubgroupCovol.domains_and_covolume
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:48:12.141317+00:00
-- url     : https://prove2.me/theorems/c93df6d4-b611-5578-8594-86b6dc9a3fc1
-- title:
--   Closed Subgroup Covol: domains and covolume
-- statement:
--   The Closed Subgroup Covol construction uses the domains and covolume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsFundamentalDomainSmulIff.lean#L185-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsFundamentalDomainSmulIff.lean#L185-L211

import Mathlib
import Definitions.hex_62.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomain
import Definitions.hex_66.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFundamentalDomainSmulIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.ClosedSubgroupCovol

theorem GlobalTheory.ClosedSubgroupCovol.domains_and_covolume (F E : Type) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E)
    (K : Subgroup (HA (AF F) σ J)) (Γ : Subgroup K)
    (hΓ : Γ = Subgroup.subgroupOf (G := HA (AF F) σ J) (HFinIn (AF F) σ J) K)
    (cov : Measure K → ℝ)
    (hcov : ∀ ν : Measure K, (∃ 𝓕 : Set K, IsFundamentalDomain Γ 𝓕 ν) →
      ∃ 𝓕 : Set K, IsFundamentalDomain Γ 𝓕 ν ∧ cov ν = (ν 𝓕).toReal)
    (μ : Measure K) (hμ : μ.IsHaarMeasure) :
    (∃ 𝓕 : Set K, IsFundamentalDomain Γ 𝓕 μ) ∧
    (∀ 𝓕 : Set K, IsFundamentalDomain Γ 𝓕 μ → cov μ = (μ 𝓕).toReal ∧ μ 𝓕 ≠ 0 ∧
      ∀ C : Set K, MeasurableSet C → (∀ m : K, ∃ γ ∈ Γ, ∃ k ∈ C, m = γ * k) → μ 𝓕 ≤ μ C) ∧
    ∀ c : NNReal, c ≠ 0 → cov (c • μ) = (c : ℝ) * cov μ := by sorry
