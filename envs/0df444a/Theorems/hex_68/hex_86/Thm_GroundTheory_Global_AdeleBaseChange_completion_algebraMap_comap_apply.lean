-- Prove2me | Theorems.hex_68.hex_86.Thm_GroundTheory_Global_AdeleBaseChange_completion_algebraMap_comap_apply
-- name    : GroundTheory.Global.AdeleBaseChange.completion_algebraMap_comap_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:45:52.455461+00:00
-- url     : https://prove2.me/theorems/68865029-aa06-53dc-bc63-24c6b9df051f
-- title:
--   Adele Base Change: completion algebra Map comap apply
-- statement:
--   The Adele Base Change construction uses the completion algebra Map comap apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Places.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Places.lean#L44-L49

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
omit [NumberField L] [NumberField L']

theorem GroundTheory.Global.AdeleBaseChange.completion_algebraMap_comap_apply (τ : L ≃+* L') (hτ : ∀ l, τ l = algebraMap L L' l)
    (w' : InfinitePlace L') (l : L) :
    algebraMap (w'.comap (algebraMap L L')).Completion w'.Completion
        (algebraMap L (w'.comap (algebraMap L L')).Completion l) =
      algebraMap L' w'.Completion (τ l) := by sorry
