-- Prove2me | Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
-- name    : GroundTheory.LocalField.Abstract.coe_conjHom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:17:40.671141+00:00
-- url     : https://prove2.me/theorems/8c8af2f9-dfab-5299-9714-8b89acd6a574
-- title:
--   Abstract: coe conj Hom
-- statement:
--   The Abstract construction uses the coe conj Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalReciprocityLimitAbstract.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalReciprocityLimitAbstract.lean#L65-L67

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

theorem GroundTheory.LocalField.Abstract.coe_conjHom (σ : G) (K : OpenSubgroup G) (τ : (K : Subgroup G)) :
    ((conjHom σ K τ : ((conjOpen σ K : OpenSubgroup G) : Subgroup G)) : G) = σ * τ * σ⁻¹ := by sorry

attribute [defeq] GroundTheory.LocalField.Abstract.coe_conjHom
