-- Prove2me | Theorems.hex_9d.hex_2d.Thm_GroundTheory_LocalField_Abstract_index_eq_mul
-- name    : GroundTheory.LocalField.Abstract.index_eq_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T12:58:56.123784+00:00
-- url     : https://prove2.me/theorems/9d2d34e9-1c47-4c0d-af55-c66afd302be9
-- title:
--   Abstract: index eq mul
-- statement:
--   The Abstract construction uses the index eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/Valuation.lean#L92-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/Valuation.lean#L92-L95

import Mathlib
import Definitions.hex_39.hex_77.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ExistsOpenSubgroupMemFixedModule
import Definitions.hex_25.hex_56.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ExistsEqNsmulOfProjEqZero
import Definitions.hex_be.hex_47.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_UniqueQuotientSubgroupOfSelf
import Definitions.hex_2e.hex_c1.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_RelIndexSup
import Definitions.hex_18.hex_7a.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Valuation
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
variable {G : Type*} [Group G]
variable (d : G →* Multiplicative ℤ̂)
variable {d}

theorem GroundTheory.LocalField.Abstract.index_eq_mul (hd : Function.Surjective d) (K : Subgroup G) :
    K.index = ramificationIndex d K * inertiaDegree d K := by sorry
