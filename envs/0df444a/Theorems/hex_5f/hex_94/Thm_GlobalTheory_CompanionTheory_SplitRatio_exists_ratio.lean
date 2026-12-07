-- Prove2me | Theorems.hex_5f.hex_94.Thm_GlobalTheory_CompanionTheory_SplitRatio_exists_ratio
-- name    : GlobalTheory.CompanionTheory.SplitRatio.exists_ratio
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:34.353481+00:00
-- url     : https://prove2.me/theorems/5f9474ee-267e-5aa9-96ee-82f8e3ba43a6
-- title:
--   Split Ratio: exists ratio
-- statement:
--   The Split Ratio construction uses the exists ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/WeilRepresentationSplittingsDiffer.lean#L63-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/WeilRepresentationSplittingsDiffer.lean#L63-L114

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_05.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_WeilRepresentationThetaEquivarianceStatement
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Definitions.hex_77.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_WeilRepresentationSplittingsDiffer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitRatio
variable (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ]

theorem GlobalTheory.CompanionTheory.SplitRatio.exists_ratio : ∀ (F : Type) [Field F] [NumberField F] [LocallyCompactSpace (AdeleRing (𝓞 F) F)] [Invertible (2 : AdeleRing (𝓞 F) F)] (κ : Type) [Fintype κ] (ψ : AddChar (AdeleRing (𝓞 F) F) ℂ), Continuous ψ → ψ ≠ 1 → (∀ a : F, ψ (algebraMap F (AdeleRing (𝓞 F) F) a) = 1) → ∀ (V : Type) [AddCommGroup V] [Module (AdeleRing (𝓞 F) F) V] (B : V → V → AdeleRing (𝓞 F) F) (d : Darboux B κ) (G : Type) [Group G] [TopologicalSpace G] (act : G → V → V) (om om' : G →* Module.End ℂ ((κ → AdeleRing (𝓞 F) F) → ℂ)), (∀ g, Function.Surjective (act g)) → IsUSplitting (adeleClass F) ψ d act om → IsUSplitting (adeleClass F) ψ d act om' → ∃ ν : G →* Circle, Continuous ν ∧ (∀ g, ∀ Φ ∈ schA F κ, om' g Φ = (ν g : ℂ) • om g Φ) ∧ ∀ g, (∀ Φ ∈ schA F κ, thetaSum F (om g Φ) = thetaSum F Φ) → (∀ Φ ∈ schA F κ, thetaSum F (om' g Φ) = thetaSum F Φ) → ν g = 1 := by sorry
