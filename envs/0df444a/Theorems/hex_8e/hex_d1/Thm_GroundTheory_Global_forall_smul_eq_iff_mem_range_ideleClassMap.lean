-- Prove2me | Theorems.hex_8e.hex_d1.Thm_GroundTheory_Global_forall_smul_eq_iff_mem_range_ideleClassMap
-- name    : GroundTheory.Global.forall_smul_eq_iff_mem_range_ideleClassMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:44:58.047939+00:00
-- url     : https://prove2.me/theorems/8ed11000-7611-5bad-a118-9a0844ee1e7d
-- title:
--   Global: forall smul eq iff mem range idele Class Map
-- statement:
--   The Global construction uses the forall smul eq iff mem range idele Class Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Action.lean#L272-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Action.lean#L272-L301

import Mathlib
import Definitions.hex_02.hex_1e.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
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
open IsDedekindDomain NumberField Topology AdeleBaseChange
open scoped NumberField.AdeleRing
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [IsGalois K L]

theorem GroundTheory.Global.forall_smul_eq_iff_mem_range_ideleClassMap (c : IdeleClassGroup L) :
    (∀ σ : L ≃ₐ[K] L, σ • c = c) ↔ c ∈ (ideleClassMap K L).range := by sorry
