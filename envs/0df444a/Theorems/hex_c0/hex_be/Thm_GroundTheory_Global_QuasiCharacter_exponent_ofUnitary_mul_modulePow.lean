-- Prove2me | Theorems.hex_c0.hex_be.Thm_GroundTheory_Global_QuasiCharacter_exponent_ofUnitary_mul_modulePow
-- name    : GroundTheory.Global.QuasiCharacter.exponent_ofUnitary_mul_modulePow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T20:57:34.104801+00:00
-- url     : https://prove2.me/theorems/c0be4d0f-2936-40d5-9702-13f8ca5a8cd3
-- title:
--   Quasi Character: exponent of Unitary mul module Pow
-- statement:
--   The Quasi Character construction uses the exponent of Unitary mul module Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacterDecomposition.lean#L107-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacterDecomposition.lean#L107-L110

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

theorem GroundTheory.Global.QuasiCharacter.exponent_ofUnitary_mul_modulePow (χ : HeckeCharacter K) (σ : ℝ) :
    (ofUnitary χ * modulePow (σ : ℂ)).exponent = σ := by sorry
