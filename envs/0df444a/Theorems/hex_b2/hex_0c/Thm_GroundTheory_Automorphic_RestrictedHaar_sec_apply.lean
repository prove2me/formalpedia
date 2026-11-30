-- Prove2me | Theorems.hex_b2.hex_0c.Thm_GroundTheory_Automorphic_RestrictedHaar_sec_apply
-- name    : GroundTheory.Automorphic.RestrictedHaar.sec_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:13:37.35281+00:00
-- url     : https://prove2.me/theorems/b20c5389-e98a-4ab0-b7ae-113a538c2dc7
-- title:
--   Restricted Haar: sec apply
-- statement:
--   The Restricted Haar construction uses the sec apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedHaarProduct.lean#L125-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedHaarProduct.lean#L125-L125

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

theorem GroundTheory.Automorphic.RestrictedHaar.sec_apply (T : Finset ι) (a : (i : T) → G i) (i : ι) : sec C T a i = secFun T a i := by sorry
