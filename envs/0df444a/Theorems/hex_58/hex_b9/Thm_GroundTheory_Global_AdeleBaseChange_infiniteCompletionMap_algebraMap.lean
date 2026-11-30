-- Prove2me | Theorems.hex_58.hex_b9.Thm_GroundTheory_Global_AdeleBaseChange_infiniteCompletionMap_algebraMap
-- name    : GroundTheory.Global.AdeleBaseChange.infiniteCompletionMap_algebraMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:00:17.722205+00:00
-- url     : https://prove2.me/theorems/58b919f3-1467-4af9-a19b-c5e3e954ca9a
-- title:
--   Adele Base Change: infinite Completion Map algebra Map
-- statement:
--   The Adele Base Change construction uses the infinite Completion Map algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Places.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Places.lean#L79-L82

import Mathlib
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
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
open GroundTheory.Global.AdeleBaseChange
variable {L L' : Type*} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
variable {M M' : Type*} [Field M] [NumberField M] [Field M'] [NumberField M']
omit [NumberField M] [NumberField M']

theorem GroundTheory.Global.AdeleBaseChange.infiniteCompletionMap_algebraMap (τ : M ≃+* M') (w' : InfinitePlace M') (l : M) :
    infiniteCompletionMap τ w' (algebraMap M _ l) = algebraMap M' w'.Completion (τ l) := by sorry
