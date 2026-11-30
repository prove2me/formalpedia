-- Prove2me | Theorems.hex_88.hex_33.Thm_GroundTheory_Global_QuasiCharacter_unitaryPart_ofUnitary
-- name    : GroundTheory.Global.QuasiCharacter.unitaryPart_ofUnitary
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:51:21.573303+00:00
-- url     : https://prove2.me/theorems/8833def6-e087-5309-943f-91a8c7676905
-- title:
--   Quasi Character: unitary Part of Unitary
-- statement:
--   The Quasi Character construction uses the unitary Part of Unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacterDecomposition.lean#L113-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacterDecomposition.lean#L113-L115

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

theorem GroundTheory.Global.QuasiCharacter.unitaryPart_ofUnitary (χ : HeckeCharacter K) : (ofUnitary χ).unitaryPart = χ := by sorry
