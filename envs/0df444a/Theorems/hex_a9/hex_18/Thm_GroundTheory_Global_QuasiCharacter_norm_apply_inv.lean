-- Prove2me | Theorems.hex_a9.hex_18.Thm_GroundTheory_Global_QuasiCharacter_norm_apply_inv
-- name    : GroundTheory.Global.QuasiCharacter.norm_apply_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:20:43.845009+00:00
-- url     : https://prove2.me/theorems/a9186b80-eec2-5f00-9d11-668f37534bdd
-- title:
--   Quasi Character: norm apply inv
-- statement:
--   The Quasi Character construction uses the norm apply inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacter.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacter.lean#L111-L113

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

theorem GroundTheory.Global.QuasiCharacter.norm_apply_inv (c : IdeleClassGroup K) :
    ‖((ψ c⁻¹ : ℂˣ) : ℂ)‖ = ‖((ψ c : ℂˣ) : ℂ)‖⁻¹ := by sorry
