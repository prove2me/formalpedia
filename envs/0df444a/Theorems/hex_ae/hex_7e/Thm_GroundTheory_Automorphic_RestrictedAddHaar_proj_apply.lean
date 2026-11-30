-- Prove2me | Theorems.hex_ae.hex_7e.Thm_GroundTheory_Automorphic_RestrictedAddHaar_proj_apply
-- name    : GroundTheory.Automorphic.RestrictedAddHaar.proj_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:31:12.692685+00:00
-- url     : https://prove2.me/theorems/ae7ea286-dc09-4b84-9ed1-87a448e15e61
-- title:
--   Restricted Add Haar: proj apply
-- statement:
--   The Restricted Add Haar construction uses the proj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedAddHaarProduct.lean#L55-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedAddHaarProduct.lean#L55-L55

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct
import Theorems.hex_a0.hex_f2.Thm_GroundTheory_Automorphic_RestrictedHaar_proj_apply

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

theorem GroundTheory.Automorphic.RestrictedAddHaar.proj_apply (T : Finset ι) (x : Πʳ i, [G i, (C i : Set (G i))]) (i : T) : proj C T x i = x i := by sorry
