-- Prove2me | Theorems.hex_a5.hex_cc.Thm_GroundTheory_Global_AdeleBaseChange_smul_fst
-- name    : GroundTheory.Global.AdeleBaseChange.smul_fst
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:57:27.146151+00:00
-- url     : https://prove2.me/theorems/a5cc16e6-73ec-481c-b4b7-27208f484f32
-- title:
--   Adele Base Change: smul fst
-- statement:
--   The Adele Base Change construction uses the smul fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Places.lean#L124-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Places.lean#L124-L126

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
variable {K : Type*} [Field K] [NumberField K] [Algebra K M]
omit [NumberField K]

theorem GroundTheory.Global.AdeleBaseChange.smul_fst (σ : M ≃ₐ[K] M) (x : 𝔸[M]) (w' : InfinitePlace M) :
    (σ • x).1 w' = infiniteCompletionMap (σ : M ≃+* M) w' (x.1 (w'.comap ((σ : M ≃+* M) : M →+* M))) := by sorry
