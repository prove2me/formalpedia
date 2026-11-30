-- Prove2me | Theorems.hex_95.hex_60.Thm_GroundTheory_Global_QuasiCharacter_norm_eq_one_of_mem_normOneSubgroup
-- name    : GroundTheory.Global.QuasiCharacter.norm_eq_one_of_mem_normOneSubgroup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:12:03.059804+00:00
-- url     : https://prove2.me/theorems/95607ffe-ca4a-4737-998b-be87bf7bf445
-- title:
--   Quasi Character: norm eq one of mem norm One Subgroup
-- statement:
--   The Quasi Character construction uses the norm eq one of mem norm One Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacter.lean#L115-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacter.lean#L115-L131

import Mathlib
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_f5.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureNormOne
import Definitions.hex_fb.hex_06.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Topology NumberField
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
open GroundTheory.Global.QuasiCharacter
variable {K}
variable (ψ : QuasiCharacter K)

theorem GroundTheory.Global.QuasiCharacter.norm_eq_one_of_mem_normOneSubgroup {c : IdeleClassGroup K}
    (hc : c ∈ IdeleClassGroup.normOneSubgroup K) : ‖((ψ c : ℂˣ) : ℂ)‖ = 1 := by sorry
