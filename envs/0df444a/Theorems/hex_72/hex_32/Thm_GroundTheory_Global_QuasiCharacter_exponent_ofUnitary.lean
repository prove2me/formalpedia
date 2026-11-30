-- Prove2me | Theorems.hex_72.hex_32.Thm_GroundTheory_Global_QuasiCharacter_exponent_ofUnitary
-- name    : GroundTheory.Global.QuasiCharacter.exponent_ofUnitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:48:53.369957+00:00
-- url     : https://prove2.me/theorems/7232d878-4ca2-5d43-83d5-11775e4f0c8b
-- title:
--   Quasi Character: exponent of Unitary
-- statement:
--   The Quasi Character construction uses the exponent of Unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacterDecomposition.lean#L118-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacterDecomposition.lean#L118-L120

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

theorem GroundTheory.Global.QuasiCharacter.exponent_ofUnitary (χ : HeckeCharacter K) : (ofUnitary χ).exponent = 0 := by sorry
