-- Prove2me | Theorems.hex_65.hex_fb.Thm_GroundTheory_Global_AdeleBaseChange_adeleRingEquiv_fst_eq
-- name    : GroundTheory.Global.AdeleBaseChange.adeleRingEquiv_fst_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:45:32.805522+00:00
-- url     : https://prove2.me/theorems/65fb37aa-96ea-5bf3-990a-cf6821400019
-- title:
--   Adele Base Change: adele Ring Equiv fst eq
-- statement:
--   The Adele Base Change construction uses the adele Ring Equiv fst eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Places.lean#L89-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Places.lean#L89-L92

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

theorem GroundTheory.Global.AdeleBaseChange.adeleRingEquiv_fst_eq (τ : M ≃+* M') (x : 𝔸[M]) (w' : InfinitePlace M') :
    (adeleRingEquiv τ x).1 w' = infiniteCompletionMap τ w' (x.1 (w'.comap (τ : M →+* M'))) := by sorry
