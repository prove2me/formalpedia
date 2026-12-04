-- Prove2me | Theorems.hex_81.hex_e8.Thm_GlobalTheory_GraphLocal_MaxGen_maximalIdeal_locAt_eq_span
-- name    : GlobalTheory.GraphLocal.MaxGen.maximalIdeal_locAt_eq_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:47:42.999575+00:00
-- url     : https://prove2.me/theorems/81e8d717-7432-5f5b-9297-eaf4f3fd4fba
-- title:
--   Max Gen: maximal Ideal loc At eq span
-- statement:
--   The Max Gen construction uses the maximal Ideal loc At eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GraphIdealLocalizationMaximalIdealEqSpan.lean#L254-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GraphIdealLocalizationMaximalIdealEqSpan.lean#L254-L300

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_d6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToQMemMaximalIdealIff
import Definitions.hex_b6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinOrdLeOrdAdd
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_29.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GraphIdealLocalizationMaximalIdealEqSpan
import Theorems.hex_96.hex_66.Thm_GlobalTheory_GraphLocal_isLocalRing_locAt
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

theorem GlobalTheory.GraphLocal.MaxGen.maximalIdeal_locAt_eq_span : ∀ {K κ κ' L : Type} [Field K] [Field κ] [Field κ'] [Field L] [Algebra ℂ K] [Algebra ℂ κ] [Algebra ℂ κ']
    [Algebra (K ⊗[ℂ] κ') L] [IsFractionRing (K ⊗[ℂ] κ') L]
    (k : ℕ) (R : Subring K) (π : R →+* κ) (ρ : κ →ₐ[ℂ] κ') (E : Place (algebraMap ℂ K))
    (hER : E.Contains R) (t : E.ring) (zR : Fin k → R)
    (𝔭 : Ideal (tens (κ' := κ') (placeAlg E))) [𝔭.IsPrime],
  (∃ O' : Subring κ', IsLocModel (algebraMap ℂ κ') O') →
  (∀ a (h : algebraMap ℂ K a ∈ R), π ⟨algebraMap ℂ K a, h⟩ = algebraMap ℂ κ a) →
  (∀ a, algebraMap ℂ K a ∈ R) → (∀ f : κ, ∃ a b : R, π b ≠ 0 ∧ f * π b = π a) →
  (∀ r : R, (r : K) ≠ 0 → (π r = 0 ↔ 0 < E.ord r)) →
  Irreducible t → TrBasis (algebraMap ℂ κ) (fun i => π (zR i)) →
  𝔭 ∈ (graphIdeal E R π ρ).minimalPrimes →
  letI := isLocalRing_locAt (L := L) 𝔭 (IsFractionRing.injective (K ⊗[ℂ] κ') L)
  IsLocalRing.maximalIdeal (locAt (L := L) 𝔭) =
    Ideal.span (Set.range fun i => toQ 𝔭 (gens E R π ρ hER t zR i)) := by sorry
