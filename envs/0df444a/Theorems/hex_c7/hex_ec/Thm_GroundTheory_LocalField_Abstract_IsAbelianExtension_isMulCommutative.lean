-- Prove2me | Theorems.hex_c7.hex_ec.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_isMulCommutative
-- name    : GroundTheory.LocalField.Abstract.IsAbelianExtension.isMulCommutative
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:27:15.174192+00:00
-- url     : https://prove2.me/theorems/c7ec923c-173c-47c7-bb28-c8199ede6858
-- title:
--   Is Abelian Extension: is Mul Commutative
-- statement:
--   The Is Abelian Extension construction uses the is Mul Commutative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean#L26-L29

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
variable {G : Type*} [Group G] [TopologicalSpace G]
variable {K L : OpenSubgroup G}

theorem GroundTheory.LocalField.Abstract.IsAbelianExtension.isMulCommutative (h : IsAbelianExtension K L)
    [((L : Subgroup G).subgroupOf K).Normal] :
    IsMulCommutative ((K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K) := by sorry
