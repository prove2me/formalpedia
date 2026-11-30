-- Prove2me | Theorems.hex_a2.hex_2c.Thm_GroundTheory_LocalField_Abstract_TateModel_natCard_tateZero
-- name    : GroundTheory.LocalField.Abstract.TateModel.natCard_tateZero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T23:44:20.823874+00:00
-- url     : https://prove2.me/theorems/a22c7e9b-b974-47f5-a3da-92b5038ec22d
-- title:
--   Tate Model: nat Card tate Zero
-- statement:
--   The Tate Model construction uses the nat Card tate Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalAxiomTransport.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalAxiomTransport.lean#L123-L125

import Mathlib
import Definitions.hex_39.hex_77.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ExistsOpenSubgroupMemFixedModule
import Definitions.hex_54.hex_47.Def_GroundTheory_LocalFields_CompleteTrivial
import Definitions.hex_78.hex_96.Def_GroundTheory_LocalFields_LocalAxiomTransport
import Theorems.hex_4b.hex_79.Thm_GroundTheory_LocalField_mem_invariants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.Abstract
open GroundTheory.LocalField (tateNorm invariants mem_invariants TateZero TateNegOne)
variable {G : Type*} [Group G] (A : Type*) [CommGroup A] [MulDistribMulAction G A]
  (K L : Subgroup G) (Γ : Type*) [Group Γ] (M : Type*) [CommGroup M] [MulDistribMulAction Γ M]
open GroundTheory.LocalField.Abstract.TateModel
variable {A K L Γ M} (T : TateModel A K L Γ M)
variable [(L.subgroupOf K).Normal]
include T

theorem GroundTheory.LocalField.Abstract.TateModel.natCard_tateZero [Fintype Γ] [(L.subgroupOf K).FiniteIndex] :
    Nat.card (tateZero A K L) = Nat.card (TateZero Γ M) := by sorry
