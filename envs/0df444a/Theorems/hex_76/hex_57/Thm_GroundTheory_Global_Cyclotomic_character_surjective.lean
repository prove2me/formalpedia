-- Prove2me | Theorems.hex_76.hex_57.Thm_GroundTheory_Global_Cyclotomic_character_surjective
-- name    : GroundTheory.Global.Cyclotomic.character_surjective
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T07:55:58.318126+00:00
-- url     : https://prove2.me/theorems/7657ac7b-fe3d-4535-9264-09bbe16d3745
-- title:
--   Cyclotomic: character surjective
-- statement:
--   The Cyclotomic construction uses the character surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/CyclotomicCharacters/Character.lean#L210-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/CyclotomicCharacters/Character.lean#L210-L237

import Mathlib
import Definitions.hex_e8.hex_d0.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ProfiniteInteger
import Definitions.hex_58.hex_0b.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Frobenius
import Definitions.hex_41.hex_cb.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Character
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
open scoped Pointwise
open scoped GroundTheory.LocalField.Abstract
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Cyclotomic
open GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ

theorem GroundTheory.Global.Cyclotomic.character_surjective : Function.Surjective character := by sorry
