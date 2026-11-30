-- Prove2me | Theorems.hex_b1.hex_8a.Thm_GroundTheory_Automorphic_RestrictedAddHaar_projMeasure_apply
-- name    : GroundTheory.Automorphic.RestrictedAddHaar.projMeasure_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:38:20.18566+00:00
-- url     : https://prove2.me/theorems/b18a1f1d-82f4-4eeb-85f4-85bc08294473
-- title:
--   Restricted Add Haar: proj Measure apply
-- statement:
--   The Restricted Add Haar construction uses the proj Measure apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedAddHaarProduct.lean#L171-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedAddHaarProduct.lean#L171-L175

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct
import Theorems.hex_20.hex_4e.Thm_GroundTheory_Automorphic_RestrictedHaar_projMeasure_apply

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
open GroundTheory.Automorphic.RestrictedAddHaar
set_option linter.unusedSectionVars false
variable {ι : Type*} {G : ι → Type*} [∀ i, AddGroup (G i)] (C : ∀ i, AddSubgroup (G i))
variable [∀ i, TopologicalSpace (G i)]
variable [∀ i, IsTopologicalAddGroup (G i)] [∀ i, T2Space (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [MeasurableSpace (Πʳ i, [G i, (C i : Set (G i))])] [BorelSpace (Πʳ i, [G i, (C i : Set (G i))])]

theorem GroundTheory.Automorphic.RestrictedAddHaar.projMeasure_apply (μ : Measure (Πʳ i, [G i, (C i : Set (G i))]))
    (T : Finset ι) {E : Set ((i : T) → G i)} (hE : MeasurableSet E) :
    projMeasure C μ T E = μ ((box C T : Set (Πʳ i, [G i, (C i : Set (G i))])) ∩ proj C T ⁻¹' E) := by sorry
