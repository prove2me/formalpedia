-- Prove2me | Theorems.hex_75.hex_dc.Thm_GlobalTheory_ThZero_summable_nine_pow_mul_inv_sq_succ
-- name    : GlobalTheory.ThZero.summable_nine_pow_mul_inv_sq_succ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:33:36.189799+00:00
-- url     : https://prove2.me/theorems/75dca3d9-e904-56bd-abe0-016fb52372ec
-- title:
--   Th Zero: summable nine pow mul inv sq succ
-- statement:
--   The Th Zero construction uses the summable nine pow mul inv sq succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OddThetaProductSiegelEqZeroIffLattice.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OddThetaProductSiegelEqZeroIffLattice.lean#L43-L47

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_69.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaProductSiegelEqZeroIffLattice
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
open GlobalTheory GlobalTheory.ThZero

theorem GlobalTheory.ThZero.summable_nine_pow_mul_inv_sq_succ (τ : ℍ) (c : ℂ) : Summable fun n : ℕ => ‖-(ee (τ : ℂ) ^ (n + 1) * c)‖ := by sorry
