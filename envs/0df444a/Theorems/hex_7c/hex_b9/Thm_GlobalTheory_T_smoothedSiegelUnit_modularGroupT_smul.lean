-- Prove2me | Theorems.hex_7c.hex_b9.Thm_GlobalTheory_T_smoothedSiegelUnit_modularGroupT_smul
-- name    : GlobalTheory.T.smoothedSiegelUnit_modularGroupT_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:32:36.647481+00:00
-- url     : https://prove2.me/theorems/7cb9ad3a-c3a3-4fb4-9c58-8817107e2c04
-- title:
--   T: smoothed Siegel Unit modular Group T smul
-- statement:
--   The T construction uses the smoothed Siegel Unit modular Group T smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedSiegelUnitModularGroupTSmulStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedSiegelUnitModularGroupTSmulStatement.lean#L8-L9

import Mathlib
import Definitions.hex_8d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitModularGroupTSmul
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_6b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitModularGroupTSmulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.smoothedSiegelUnit_modularGroupT_smul : ∀ (c : ℕ) (x : Fin 2 → ℚ) (τ : ℍ), sg c x (ModularGroup.T • τ) = sg c (act x ModularGroup.T) τ := by sorry
