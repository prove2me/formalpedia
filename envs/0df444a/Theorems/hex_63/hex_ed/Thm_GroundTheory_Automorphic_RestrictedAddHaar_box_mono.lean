-- Prove2me | Theorems.hex_63.hex_ed.Thm_GroundTheory_Automorphic_RestrictedAddHaar_box_mono
-- name    : GroundTheory.Automorphic.RestrictedAddHaar.box_mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:47:47.789222+00:00
-- url     : https://prove2.me/theorems/63ed74bb-a56a-5b40-be22-0cf3f71165fd
-- title:
--   Restricted Add Haar: box mono
-- statement:
--   The Restricted Add Haar construction uses the box mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedAddHaarProduct.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedAddHaarProduct.lean#L35-L36

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct
import Theorems.hex_e7.hex_6c.Thm_GroundTheory_Automorphic_RestrictedHaar_box_mono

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

theorem GroundTheory.Automorphic.RestrictedAddHaar.box_mono {T T' : Finset ι} (h : T ⊆ T') : box C T ≤ box C T' := by sorry
