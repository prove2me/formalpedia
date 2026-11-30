-- Prove2me | Theorems.hex_69.hex_2d.Thm_GroundTheory_Global_QuasiCharacter_ofUnitary_unitaryPart_mul_modulePow_exponent
-- name    : GroundTheory.Global.QuasiCharacter.ofUnitary_unitaryPart_mul_modulePow_exponent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:02:13.525023+00:00
-- url     : https://prove2.me/theorems/692d7102-0316-5dd4-83a1-8be8eed12563
-- title:
--   Quasi Character: of Unitary unitary Part mul module Pow exponent
-- statement:
--   The Quasi Character construction uses the of Unitary unitary Part mul module Pow exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacterDecomposition.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacterDecomposition.lean#L91-L93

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

theorem GroundTheory.Global.QuasiCharacter.ofUnitary_unitaryPart_mul_modulePow_exponent :
    ofUnitary ψ.unitaryPart * modulePow (ψ.exponent : ℂ) = ψ := by sorry
