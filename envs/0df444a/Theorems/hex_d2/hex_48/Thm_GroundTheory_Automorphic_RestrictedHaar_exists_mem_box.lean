-- Prove2me | Theorems.hex_d2.hex_48.Thm_GroundTheory_Automorphic_RestrictedHaar_exists_mem_box
-- name    : GroundTheory.Automorphic.RestrictedHaar.exists_mem_box
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:13:27.895594+00:00
-- url     : https://prove2.me/theorems/d248391e-420b-5378-ac94-0f47b2bce61e
-- title:
--   Restricted Haar: exists mem box
-- statement:
--   The Restricted Haar construction uses the exists mem box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedHaarProduct.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedHaarProduct.lean#L69-L73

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

theorem GroundTheory.Automorphic.RestrictedHaar.exists_mem_box (x : Πʳ i, [G i, (C i : Set (G i))]) : ∃ T : Finset ι, x ∈ box C T := by sorry
