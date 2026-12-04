-- Prove2me | Theorems.hex_59.hex_96.Thm_GroundTheory_Global_abelianization_of_injective
-- name    : GroundTheory.Global.abelianization_of_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:32:27.554589+00:00
-- url     : https://prove2.me/theorems/5996d7bc-b9d5-59d6-beae-b43b79e41d59
-- title:
--   Global: abelianization of injective
-- statement:
--   The Global construction uses the abelianization of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/RealPlacesQuadratic.lean#L38-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/RealPlacesQuadratic.lean#L38-L47

import Mathlib
import Definitions.hex_85.hex_77.Def_GroundTheory_GlobalFields_GlobalReciprocity_Layers
import Definitions.hex_0c.hex_b8.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlacesQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section

theorem GroundTheory.Global.abelianization_of_injective {Γ : Type*} [Group Γ] [IsMulCommutative Γ] :
    Function.Injective (Abelianization.of : Γ →* Abelianization Γ) := by sorry
