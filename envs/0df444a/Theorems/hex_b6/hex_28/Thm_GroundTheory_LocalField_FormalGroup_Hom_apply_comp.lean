-- Prove2me | Theorems.hex_b6.hex_28.Thm_GroundTheory_LocalField_FormalGroup_Hom_apply_comp
-- name    : GroundTheory.LocalField.FormalGroup.Hom.apply_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:18:41.466418+00:00
-- url     : https://prove2.me/theorems/b6287098-839e-51bd-9752-e294134fe34b
-- title:
--   Hom: apply comp
-- statement:
--   The Hom construction uses the apply comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/Basics.lean#L180-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/Basics.lean#L180-L182

import Mathlib
import Definitions.hex_e0.hex_ce.Def_GroundTheory_LocalFields_FormalGroups_Inverse
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open MvPowerSeries
variable {R : Type*} [CommRing R]
variable {F G H : FormalGroup R}
open GroundTheory.LocalField.FormalGroup.Hom

theorem GroundTheory.LocalField.FormalGroup.Hom.apply_comp (g : Hom G H) (f : Hom F G) {σ : Type*} (x : F.Point σ) :
    (g.comp f).apply x = g.apply (f.apply x) := by sorry
