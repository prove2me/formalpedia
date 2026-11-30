-- Prove2me | Theorems.hex_50.hex_5a.Thm_GroundTheory_Global_AdeleBaseChange_adeleRingEquiv_fst
-- name    : GroundTheory.Global.AdeleBaseChange.adeleRingEquiv_fst
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:45:33.520443+00:00
-- url     : https://prove2.me/theorems/505aec5e-9fb5-52ef-8c76-eedd264c2b2d
-- title:
--   Adele Base Change: adele Ring Equiv fst
-- statement:
--   The Adele Base Change construction uses the adele Ring Equiv fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Places.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Places.lean#L28-L34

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

theorem GroundTheory.Global.AdeleBaseChange.adeleRingEquiv_fst (τ : L ≃+* L') (hτ : ∀ l, τ l = algebraMap L L' l) (x : 𝔸[L])
    (w' : InfinitePlace L') :
    (adeleRingEquiv τ x).1 w' =
      algebraMap (w'.comap (algebraMap L L')).Completion w'.Completion
        (x.1 (w'.comap (algebraMap L L'))) := by sorry
