-- Prove2me | Theorems.hex_ca.hex_93.Thm_GroundTheory_Global_ideleClassMap_ideleClassMap
-- name    : GroundTheory.Global.ideleClassMap_ideleClassMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:33:18.11967+00:00
-- url     : https://prove2.me/theorems/ca93c558-ba74-4f86-96e7-ce158e57d11e
-- title:
--   Global: idele Class Map idele Class Map
-- statement:
--   The Global construction uses the idele Class Map idele Class Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/IdeleNorms/InfiniteAdeleRingMapInfiniteAdeleRingMap.lean#L117-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/IdeleNorms/InfiniteAdeleRingMapInfiniteAdeleRingMap.lean#L117-L120

import Mathlib
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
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
open IsDedekindDomain NumberField
open scoped NumberField.AdeleRing NumberField.LiesOver
noncomputable section
open AdeleBaseChange
variable {K L M : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]

theorem GroundTheory.Global.ideleClassMap_ideleClassMap (c : IdeleClassGroup K) :
    ideleClassMap L M (ideleClassMap K L c) = ideleClassMap K M c := by sorry
