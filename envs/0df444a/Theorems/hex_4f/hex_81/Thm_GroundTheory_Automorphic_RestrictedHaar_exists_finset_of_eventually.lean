-- Prove2me | Theorems.hex_4f.hex_81.Thm_GroundTheory_Automorphic_RestrictedHaar_exists_finset_of_eventually
-- name    : GroundTheory.Automorphic.RestrictedHaar.exists_finset_of_eventually
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:13:43.122125+00:00
-- url     : https://prove2.me/theorems/4f81b7b8-da60-4693-b6f3-d10c933f7526
-- title:
--   Restricted Haar: exists finset of eventually
-- statement:
--   The Restricted Haar construction uses the exists finset of eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedHaarProduct.lean#L370-L375
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedHaarProduct.lean#L370-L375

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped ENNReal RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RestrictedHaar
set_option linter.unusedSectionVars false
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] (C : ∀ i, Subgroup (G i))
variable [∀ i, TopologicalSpace (G i)]
variable [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, LocallyCompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [MeasurableSpace (Πʳ i, [G i, (C i : Set (G i))])] [BorelSpace (Πʳ i, [G i, (C i : Set (G i))])]

theorem GroundTheory.Automorphic.RestrictedHaar.exists_finset_of_eventually {F : ∀ i, G i → ℂ} (hF1 : ∀ᶠ i in cofinite, ∀ c ∈ C i, F i c = 1) :
    ∃ T₀ : Finset ι, ∀ i ∉ T₀, ∀ c ∈ C i, F i c = 1 := by sorry
