-- Prove2me | Theorems.hex_6b.hex_ee.Thm_GroundTheory_Automorphic_RestrictedAddHaar_proj_sec
-- name    : GroundTheory.Automorphic.RestrictedAddHaar.proj_sec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:43:59.731192+00:00
-- url     : https://prove2.me/theorems/6bee1fec-3389-45e5-920f-2fe858b83faf
-- title:
--   Restricted Add Haar: proj sec
-- statement:
--   The Restricted Add Haar construction uses the proj sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedAddHaarProduct.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedAddHaarProduct.lean#L101-L103

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct
import Theorems.hex_b7.hex_95.Thm_GroundTheory_Automorphic_RestrictedHaar_proj_sec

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

theorem GroundTheory.Automorphic.RestrictedAddHaar.proj_sec (T : Finset ι) (a : (i : T) → G i) : proj C T (sec C T a) = a := by sorry
