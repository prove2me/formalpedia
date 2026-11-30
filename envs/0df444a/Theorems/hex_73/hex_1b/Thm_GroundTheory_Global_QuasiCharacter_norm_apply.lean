-- Prove2me | Theorems.hex_73.hex_1b.Thm_GroundTheory_Global_QuasiCharacter_norm_apply
-- name    : GroundTheory.Global.QuasiCharacter.norm_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:49:13.554541+00:00
-- url     : https://prove2.me/theorems/731be065-b1b6-5762-a4cb-7f47aa394778
-- title:
--   Quasi Character: norm apply
-- statement:
--   The Quasi Character construction uses the norm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacterDecomposition.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacterDecomposition.lean#L95-L98

import Mathlib
import Definitions.hex_fb.hex_06.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacter
import Definitions.hex_05.hex_7c.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacterDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GroundTheory GroundTheory.Global
noncomputable section
open GroundTheory.Global.QuasiCharacter
variable {K : Type*} [Field K] [NumberField K]
variable (ψ : QuasiCharacter K)

theorem GroundTheory.Global.QuasiCharacter.norm_apply (c : IdeleClassGroup K) :
    ‖((ψ c : ℂˣ) : ℂ)‖ = (IdeleClassGroup.ideleModule K c : ℝ) ^ ψ.exponent := by sorry
