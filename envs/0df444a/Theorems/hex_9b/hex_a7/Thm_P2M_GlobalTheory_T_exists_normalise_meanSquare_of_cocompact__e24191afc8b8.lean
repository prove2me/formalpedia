-- Prove2me | Theorems.hex_9b.hex_a7.Thm_P2M_GlobalTheory_T_exists_normalise_meanSquare_of_cocompact__e24191afc8b8
-- name    : P2M_GlobalTheory_T_exists_normalise_meanSquare_of_cocompact__e24191afc8b8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:39:37.79789+00:00
-- url     : https://prove2.me/theorems/9ba7d59e-f31d-4a54-a7c3-7241e7ceaf72
-- title:
--   P2 M Global Theory T exists normalise mean Square of cocompact  e24191afc8b8: P2 M Global Theory T exists normalise mean Square of cocompact  e24191afc8b8
-- statement:
--   The P2 M Global Theory T exists normalise mean Square of cocompact  e24191afc8b8 construction uses the P2 M Global Theory T exists normalise mean Square of cocompact  e24191afc8b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsNormaliseMeanSquareOfCocompactStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsNormaliseMeanSquareOfCocompactStatement.lean#L6-L7

import Mathlib
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNormaliseMeanSquareOfCocompact
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_95.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNormaliseMeanSquareOfCocompactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_normalise_meanSquare_of_cocompact__e24191afc8b8 : ∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (Γ : AddSubgroup G) [DiscreteTopology Γ] (K : Set G), IsCompact K → (∀ x : G, ∃ g ∈ Γ, g + x ∈ K) → ∀ f : G → ℂ, Continuous f → f ≠ 0 → (∀ g ∈ Γ, ∀ w, ‖f (g + w)‖ = ‖f w‖) → (∃ (μ : MeasureTheory.Measure G) (𝓕 : Set G), μ.IsAddHaarMeasure ∧ MeasureTheory.IsAddFundamentalDomain Γ 𝓕 μ ∧ μ 𝓕 = 1) ∧ ∃ c : ℂ, ∀ (μ : MeasureTheory.Measure G) (𝓕 : Set G), μ.IsAddHaarMeasure → MeasureTheory.IsAddFundamentalDomain Γ 𝓕 μ → μ 𝓕 = 1 → ∫ w in 𝓕, ‖c * f w‖ ^ 2 ∂μ = 1 := by sorry

alias «GlobalTheory».«T».«exists_normalise_meanSquare_of_cocompact'» := P2M_GlobalTheory_T_exists_normalise_meanSquare_of_cocompact__e24191afc8b8
