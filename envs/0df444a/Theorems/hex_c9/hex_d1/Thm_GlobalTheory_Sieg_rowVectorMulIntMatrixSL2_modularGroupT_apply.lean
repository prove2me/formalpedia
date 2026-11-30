-- Prove2me | Theorems.hex_c9.hex_d1.Thm_GlobalTheory_Sieg_rowVectorMulIntMatrixSL2_modularGroupT_apply
-- name    : GlobalTheory.Sieg.rowVectorMulIntMatrixSL2_modularGroupT_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:24:49.407726+00:00
-- url     : https://prove2.me/theorems/c9d1e20f-8244-5931-85a7-b4402c24ec00
-- title:
--   Sieg: row Vector Mul Int Matrix SL2 modular Group T apply
-- statement:
--   The Sieg construction uses the row Vector Mul Int Matrix SL2 modular Group T apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedSiegelUnitModularGroupTSmul.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedSiegelUnitModularGroupTSmul.lean#L18-L19

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_8d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitModularGroupTSmul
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
open GlobalTheory GlobalTheory.Sieg

theorem GlobalTheory.Sieg.rowVectorMulIntMatrixSL2_modularGroupT_apply (x : Fin 2 → ℚ) : act x ModularGroup.T 0 = x 0 ∧ act x ModularGroup.T 1 = x 0 + x 1 := by sorry
