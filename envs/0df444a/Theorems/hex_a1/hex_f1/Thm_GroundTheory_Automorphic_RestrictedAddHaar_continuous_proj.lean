-- Prove2me | Theorems.hex_a1.hex_f1.Thm_GroundTheory_Automorphic_RestrictedAddHaar_continuous_proj
-- name    : GroundTheory.Automorphic.RestrictedAddHaar.continuous_proj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:32:18.847914+00:00
-- url     : https://prove2.me/theorems/a1f1ed46-7f9e-5e22-9d4c-73484566f67a
-- title:
--   Restricted Add Haar: continuous proj
-- statement:
--   The Restricted Add Haar construction uses the continuous proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedAddHaarProduct.lean#L107-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedAddHaarProduct.lean#L107-L108

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct
import Theorems.hex_21.hex_14.Thm_GroundTheory_Automorphic_RestrictedHaar_continuous_proj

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

theorem GroundTheory.Automorphic.RestrictedAddHaar.continuous_proj (T : Finset ι) : Continuous (proj C T) := by sorry
