-- Prove2me | Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
-- name    : GroundTheory.LocalField.Abstract.limitConj_mk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:17:47.712181+00:00
-- url     : https://prove2.me/theorems/5233a60c-c483-527b-8342-9859df74f6f8
-- title:
--   Abstract: limit Conj mk
-- statement:
--   The Abstract construction uses the limit Conj mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalReciprocityLimitAbstract.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalReciprocityLimitAbstract.lean#L78-L81

import Mathlib
import Definitions.hex_8f.hex_ff.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ReciprocityAbelianizationRestrictReciprocityLimi
import Definitions.hex_47.hex_2a.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Functoriality
import Definitions.hex_94.hex_b1.Def_GroundTheory_LocalFields_LocalReciprocityLimitAbstract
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
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GroundTheory.LocalField.Abstract.limitConj_mk (σ : G) (K : OpenSubgroup G) (g : (K : Subgroup G)) :
    limitConj σ K (g : TopologicalAbelianization (K : Subgroup G)) =
      (conjHom σ K g : TopologicalAbelianization ((conjOpen σ K : OpenSubgroup G) : Subgroup G)) := by sorry

attribute [defeq] GroundTheory.LocalField.Abstract.limitConj_mk
