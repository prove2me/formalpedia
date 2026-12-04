-- Prove2me | Theorems.hex_4c.hex_d8.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_zpow
-- name    : GroundTheory.PAdicHodge.PhiModule.UnitOrd.map_zpow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:40:48.860481+00:00
-- url     : https://prove2.me/theorems/4cd82c09-c44f-596c-bcb6-405092a5008e
-- title:
--   Unit Ord: map zpow
-- statement:
--   The Unit Ord construction uses the map zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaTrivialUnits.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaTrivialUnits.lean#L17-L20

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialSB
import Definitions.hex_a6.hex_85.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Module PhiModule
open GroundTheory.PAdicHodge.PhiModule GroundTheory.PAdicHodge.PhiModule.UnitOrd
variable {R : Type*} [CommRing R] {φ : R →+* R} (v : UnitOrd R φ)

theorem GroundTheory.PAdicHodge.PhiModule.UnitOrd.map_zpow (a : Rˣ) (k : ℤ) : v.ord (a ^ k) = k * v.ord a := by sorry
