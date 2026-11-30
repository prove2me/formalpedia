-- Prove2me | Theorems.hex_84.hex_a7.Thm_GlobalTheory_LocLanglands_InvInt_exists_invariant_form
-- name    : GlobalTheory.LocLanglands.InvInt.exists_invariant_form
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:38:28.729524+00:00
-- url     : https://prove2.me/theorems/84a78984-308a-5e45-af7b-220b0a7e7f00
-- title:
--   Inv Int: exists invariant form
-- statement:
--   The Inv Int construction uses the exists invariant form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasCompactSupportDescend.lean#L72-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasCompactSupportDescend.lean#L72-L131

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_ec.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientInvariantMeasureExistsUniqueUnimodular
import Definitions.hex_8f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarIsMulRightInvariant
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_b0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasCompactSupportDescend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology
open scoped Pointwise
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.InvInt
variable {G : Type} [Group G] (H : Subgroup G)
variable {H}
variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.LocLanglands.InvInt.exists_invariant_form [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (hH : IsClosed (H : Set G))
    (uG : GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.IsUnimodular G) (uH : GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.IsUnimodular H)
    (K : Subgroup G) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) :
    ∃ I : (G → ℂ) →ₗ[ℂ] ℂ,
      (∀ f : G → ℂ, (∀ u ∈ H, ∀ g, f (u * g) = f g) → Continuous f →
        (∃ C : Set G, IsCompact C ∧ ∀ g, f g ≠ 0 → ∃ u ∈ H, ∃ c ∈ C, g = u * c) →
        ∀ x, I (fun g => f (g * x)) = I f) ∧
      I (((H : Set G) * (K : Set G)).indicator fun _ => 1) ≠ 0 := by sorry
