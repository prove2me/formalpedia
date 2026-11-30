-- Prove2me | Theorems.hex_9a.hex_1d.Thm_GroundTheory_Global_AdeleBaseChange_completionMap_below_algebraMap
-- name    : GroundTheory.Global.AdeleBaseChange.completionMap_below_algebraMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:45:52.45568+00:00
-- url     : https://prove2.me/theorems/9a1d499a-4aeb-52dd-9c42-d4f4d890ea17
-- title:
--   Adele Base Change: completion Map below algebra Map
-- statement:
--   The Adele Base Change construction uses the completion Map below algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Places.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Places.lean#L36-L40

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

theorem GroundTheory.Global.AdeleBaseChange.completionMap_below_algebraMap (τ : L ≃+* L') (hτ : ∀ l, τ l = algebraMap L L' l)
    (w' : HeightOneSpectrum (𝓞 L')) (l : L) :
    SemiLocal.completionMap (below L w') w' (algebraMap L ((below L w').adicCompletion L) l) =
      algebraMap L' (w'.adicCompletion L') (τ l) := by sorry
