-- Prove2me | Theorems.hex_8d.hex_bb.Thm_GlobalTheory_GraphLocal_MaxGen_map_eq_zero_of_gens
-- name    : GlobalTheory.GraphLocal.MaxGen.map_eq_zero_of_gens
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:47:21.134365+00:00
-- url     : https://prove2.me/theorems/8dbbecb8-836c-545d-8287-11e1d608933b
-- title:
--   Max Gen: map eq zero of gens
-- statement:
--   The Max Gen construction uses the map eq zero of gens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GraphIdealLocalizationMaximalIdealEqSpan.lean#L156-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GraphIdealLocalizationMaximalIdealEqSpan.lean#L156-L252

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_d6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToQMemMaximalIdealIff
import Definitions.hex_b6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinOrdLeOrdAdd
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_29.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GraphIdealLocalizationMaximalIdealEqSpan
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair GlobalTheory.GraphLocal
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GraphLocal GlobalTheory.GraphLocal.MaxGen
variable {K κ' : Type} [Field K] [Field κ'] [Algebra ℂ K] [Algebra ℂ κ']
variable {κ : Type} [Field κ] [Algebra ℂ κ]

theorem GlobalTheory.GraphLocal.MaxGen.map_eq_zero_of_gens {k : ℕ} (R : Subring K) (π : R →+* κ) (ρ : κ →ₐ[ℂ] κ')
    (E : Place (algebraMap ℂ K)) (hER : E.Contains R) (t : E.ring) (zR : Fin k → R)
    (𝔭 : Ideal (tens (κ' := κ') (placeAlg E)))
    (hπc : ∀ a (h : algebraMap ℂ K a ∈ R), π ⟨algebraMap ℂ K a, h⟩ = algebraMap ℂ κ a)
    (hRc : ∀ a, algebraMap ℂ K a ∈ R) (hfr : ∀ f : κ, ∃ a b : R, π b ≠ 0 ∧ f * π b = π a)
    (hker : ∀ r : R, (r : K) ≠ 0 → (π r = 0 ↔ 0 < E.ord r)) (ht : Irreducible t)
    (hz : IsTranscendenceBasis ℂ fun i => π (zR i))
    (h𝔭 : 𝔭 ∈ (graphIdeal E R π ρ).minimalPrimes)
    {D : Type} [CommRing D] [IsLocalRing D] (μ : tens (κ' := κ') (placeAlg E) →+* D)
    (hμ : ∀ b, IsUnit (μ b) ↔ b ∉ 𝔭) (hg : ∀ i, μ (gens E R π ρ hER t zR i) = 0) :
    ∀ b ∈ 𝔭, μ b = 0 := by sorry
