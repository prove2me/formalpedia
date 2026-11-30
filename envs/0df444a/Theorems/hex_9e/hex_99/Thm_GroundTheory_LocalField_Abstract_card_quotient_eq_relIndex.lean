-- Prove2me | Theorems.hex_9e.hex_99.Thm_GroundTheory_LocalField_Abstract_card_quotient_eq_relIndex
-- name    : GroundTheory.LocalField.Abstract.card_quotient_eq_relIndex
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T09:56:02.831513+00:00
-- url     : https://prove2.me/theorems/9e99423c-7782-56cc-937a-8f1ffcefe24f
-- title:
--   Abstract: card quotient eq rel Index
-- statement:
--   The Abstract construction uses the card quotient eq rel Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/IsoPGroup.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/IsoPGroup.lean#L21-L23

import Mathlib
import Definitions.hex_79.hex_54.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_IsoCyclic
import Definitions.hex_5b.hex_26.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_FunctorialityTransfer
import Definitions.hex_78.hex_7c.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_IsoPGroup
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
open ProfiniteInteger
variable {G : Type*} [Group G]

theorem GroundTheory.LocalField.Abstract.card_quotient_eq_relIndex (K L : Subgroup G) :
    Nat.card (K ⧸ L.subgroupOf K) = L.relIndex K := by sorry
