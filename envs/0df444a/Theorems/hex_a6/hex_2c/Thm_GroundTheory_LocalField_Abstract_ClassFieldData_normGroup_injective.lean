-- Prove2me | Theorems.hex_a6.hex_2c.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_normGroup_injective
-- name    : GroundTheory.LocalField.Abstract.ClassFieldData.normGroup_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:18:38.357406+00:00
-- url     : https://prove2.me/theorems/a62cca90-19d6-5bf4-8f54-8573fe0f521d
-- title:
--   Class Field Data: norm Group injective
-- statement:
--   The Class Field Data construction uses the norm Group injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean#L218-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean#L218-L220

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

theorem GroundTheory.LocalField.Abstract.ClassFieldData.normGroup_injective (K : OpenSubgroup G) :
    Function.Injective fun L : {L : OpenSubgroup G // IsAbelianExtension K L} => normGroup A K L := by sorry
