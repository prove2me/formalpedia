-- Prove2me | Theorems.hex_97.hex_b5.Thm_GroundTheory_LocalField_Abstract_isAbelianExtension_self
-- name    : GroundTheory.LocalField.Abstract.isAbelianExtension_self
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:47:37.157728+00:00
-- url     : https://prove2.me/theorems/97b5cb8b-f9f3-59f1-96c3-973f3e340550
-- title:
--   Abstract: is Abelian Extension self
-- statement:
--   The Abstract construction uses the is Abelian Extension self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean#L43-L44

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

theorem GroundTheory.LocalField.Abstract.isAbelianExtension_self (K : OpenSubgroup G) : IsAbelianExtension K K := by sorry
