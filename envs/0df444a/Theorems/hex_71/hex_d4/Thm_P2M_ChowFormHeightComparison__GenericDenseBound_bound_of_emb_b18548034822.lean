-- Prove2me | Theorems.hex_71.hex_d4.Thm_P2M_ChowFormHeightComparison__GenericDenseBound_bound_of_emb_b18548034822
-- name    : P2M_ChowFormHeightComparison__GenericDenseBound_bound_of_emb_b18548034822
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:52:09.684604+00:00
-- url     : https://prove2.me/theorems/71d49b71-5d37-4118-9010-6d66131413ad
-- title:
--   P2 M Chow Form Height Comparison  Generic Dense Bound bound of emb b18548034822: P2 M Chow Form Height Comparison  Generic Dense Bound bound of emb b18548034822
-- statement:
--   The P2 M Chow Form Height Comparison  Generic Dense Bound bound of emb b18548034822 construction uses the P2 M Chow Form Height Comparison  Generic Dense Bound bound of emb b18548034822 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ContinuousAeval.lean#L132-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ContinuousAeval.lean#L132-L152

import Mathlib
import Definitions.hex_0d.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatPrimeDense
import Definitions.hex_4e.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFiniteSeparatingModel
import Definitions.hex_1d.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsNear
import Definitions.hex_56.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsBounded
import Definitions.hex_7f.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPolyNonvanishDense
import Definitions.hex_e0.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNoetherProjection
import Definitions.hex_05.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsLiftToZeros
import Definitions.hex_6d.hex_21.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ContinuousAeval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology NumberField
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.GenericDenseBound

theorem P2M_ChowFormHeightComparison__GenericDenseBound_bound_of_emb_b18548034822 {K B Ω : Type} [Field K] [NumberField K] [CommRing B] [IsDomain B] [Algebra.FiniteType ℤ B]
    [Field Ω] [Algebra B Ω] [IsFractionRing B Ω] (ι : K →+* Ω) (a₀ : 𝓞 K →+* B)
    (ha : ∀ c : 𝓞 K, algebraMap B Ω (a₀ c) = ι (c : K)) (x : B →+* ℂ) {J : Type} (r : J → B)
    (F G : (K →+* ℂ) → (J → ℂ) → ℝ) (hF : ∀ σ, Continuous (F σ)) (hG : ∀ σ, Continuous (G σ))
    (h : ∀ ρ : Ω →+* ℂ, F (ρ.comp ι) (fun j => ρ (algebraMap B Ω (r j))) ≤ G (ρ.comp ι) (fun j => ρ (algebraMap B Ω (r j)))) :
    ∃ σ : K →+* ℂ, σ.comp (algebraMap (𝓞 K) K) = x.comp a₀ ∧ F σ (fun j => x (r j)) ≤ G σ (fun j => x (r j)) := by sorry

alias «ChowFormHeightComparison₂».«GenericDenseBound».«bound_of_emb» := P2M_ChowFormHeightComparison__GenericDenseBound_bound_of_emb_b18548034822
