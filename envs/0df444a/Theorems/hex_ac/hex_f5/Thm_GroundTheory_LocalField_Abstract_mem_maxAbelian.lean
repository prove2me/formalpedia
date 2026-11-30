-- Prove2me | Theorems.hex_ac.hex_f5.Thm_GroundTheory_LocalField_Abstract_mem_maxAbelian
-- name    : GroundTheory.LocalField.Abstract.mem_maxAbelian
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:52:45.310206+00:00
-- url     : https://prove2.me/theorems/acf50e71-bf9a-5a99-a062-a77cb9e96c97
-- title:
--   Abstract: mem max Abelian
-- statement:
--   The Abstract construction uses the mem max Abelian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean#L54-L57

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
variable [IsTopologicalGroup G]

theorem GroundTheory.LocalField.Abstract.mem_maxAbelian (hLK : L ≤ K) (x : (K : Subgroup G)) :
    (x : G) ∈ (maxAbelian hLK : Subgroup G) ↔
      x ∈ (L : Subgroup G).subgroupOf K ⊔ commutator (K : Subgroup G) := by sorry
