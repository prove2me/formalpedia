-- Prove2me | Theorems.hex_4c.hex_3d.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_exists_normGroup_eq_of_le_of_isAbelianExtension
-- name    : GroundTheory.LocalField.Abstract.ClassFieldData.exists_normGroup_eq_of_le_of_isAbelianExtension
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:48:16.835164+00:00
-- url     : https://prove2.me/theorems/4c3df787-c4e5-4762-b534-9fbe3a1c65c0
-- title:
--   Class Field Data: exists norm Group eq of le of is Abelian Extension
-- statement:
--   The Class Field Data construction uses the exists norm Group eq of le of is Abelian Extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean#L222-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean#L222-L252

import Mathlib
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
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
open GroundTheory.LocalField.Abstract.ClassFieldData
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {A : Type*} [CommGroup A] [MulDistribMulAction G A]
  (D : ClassFieldData G A) (hax : ClassFieldAxiom G A) [IsDiscreteModule G A]
variable {K L L' : OpenSubgroup G}
include D hax

theorem GroundTheory.LocalField.Abstract.ClassFieldData.exists_normGroup_eq_of_le_of_isAbelianExtension (hL : IsAbelianExtension K L)
    {B : Subgroup (fixedModule A (K : Subgroup G))} (hB : normGroup A K L ≤ B) :
    ∃ H : OpenSubgroup G, IsAbelianExtension K H ∧ L ≤ H ∧ normGroup A K H = B := by sorry
