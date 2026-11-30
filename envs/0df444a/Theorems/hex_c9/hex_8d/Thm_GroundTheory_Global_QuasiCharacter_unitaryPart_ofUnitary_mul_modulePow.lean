-- Prove2me | Theorems.hex_c9.hex_8d.Thm_GroundTheory_Global_QuasiCharacter_unitaryPart_ofUnitary_mul_modulePow
-- name    : GroundTheory.Global.QuasiCharacter.unitaryPart_ofUnitary_mul_modulePow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:38:36.947473+00:00
-- url     : https://prove2.me/theorems/c98df4dd-3566-4e13-bf52-b716e3d0a40f
-- title:
--   Quasi Character: unitary Part of Unitary mul module Pow
-- statement:
--   The Quasi Character construction uses the unitary Part of Unitary mul module Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacterDecomposition.lean#L101-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacterDecomposition.lean#L101-L104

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

theorem GroundTheory.Global.QuasiCharacter.unitaryPart_ofUnitary_mul_modulePow (χ : HeckeCharacter K) (σ : ℝ) :
    (ofUnitary χ * modulePow (σ : ℂ)).unitaryPart = χ := by sorry
