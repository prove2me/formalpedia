-- Prove2me | Theorems.hex_be.hex_4d.Thm_GroundTheory_Global_AdeleBaseChange_comapPrime_asIdeal
-- name    : GroundTheory.Global.AdeleBaseChange.comapPrime_asIdeal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:45:52.550072+00:00
-- url     : https://prove2.me/theorems/be4db222-a5a8-5911-b162-51449e3bed8a
-- title:
--   Adele Base Change: comap Prime as Ideal
-- statement:
--   The Adele Base Change construction uses the comap Prime as Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Places.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Places.lean#L58-L60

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

theorem GroundTheory.Global.AdeleBaseChange.comapPrime_asIdeal (τ : M ≃+* M') (w' : HeightOneSpectrum (𝓞 M')) :
    (comapPrime τ w').asIdeal = w'.asIdeal.comap (RingOfIntegers.mapRingHom (τ : M →+* M')) := by sorry
