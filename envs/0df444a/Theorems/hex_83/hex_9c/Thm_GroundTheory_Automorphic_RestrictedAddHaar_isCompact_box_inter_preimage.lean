-- Prove2me | Theorems.hex_83.hex_9c.Thm_GroundTheory_Automorphic_RestrictedAddHaar_isCompact_box_inter_preimage
-- name    : GroundTheory.Automorphic.RestrictedAddHaar.isCompact_box_inter_preimage
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:31:10.9806+00:00
-- url     : https://prove2.me/theorems/839c5758-b360-4e35-b52f-b5bd9ca52c5f
-- title:
--   Restricted Add Haar: is Compact box inter preimage
-- statement:
--   The Restricted Add Haar construction uses the is Compact box inter preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedAddHaarProduct.lean#L115-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedAddHaarProduct.lean#L115-L159

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct
import Theorems.hex_eb.hex_35.Thm_GroundTheory_Automorphic_RestrictedHaar_isCompact_box_inter_preimage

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

theorem GroundTheory.Automorphic.RestrictedAddHaar.isCompact_box_inter_preimage [∀ i, IsTopologicalAddGroup (G i)] [∀ i, T2Space (G i)] (hCo : ∀ i, IsOpen (C i : Set (G i)))
    (hCc : ∀ i, IsCompact (C i : Set (G i))) (T : Finset ι) {E : Set ((i : T) → G i)}
    (hE : IsCompact E) :
    IsCompact ((box C T : Set (Πʳ i, [G i, (C i : Set (G i))])) ∩ proj C T ⁻¹' E) := by sorry
