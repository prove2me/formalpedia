-- Prove2me | Theorems.hex_51.hex_be.Thm_GlobalTheory_norm_pow_le_const_mul_one_add_sum_abs_coord_pow
-- name    : GlobalTheory.norm_pow_le_const_mul_one_add_sum_abs_coord_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:24:56.148378+00:00
-- url     : https://prove2.me/theorems/51be0ac5-9e41-5d32-87c0-16d0d8df369f
-- title:
--   Global Theory: norm pow le const mul one add sum abs coord pow
-- statement:
--   The Global Theory construction uses the norm pow le const mul one add sum abs coord pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormPowLeConstMulOneAddSumAbsBasisCoordPow.lean#L10-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormPowLeConstMulOneAddSumAbsBasisCoordPow.lean#L10-L49

import Mathlib
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Definitions.hex_8b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPowLeConstMulOneAddSumAbsBasisCoordPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField
open scoped Classical
open GlobalTheory

theorem GlobalTheory.norm_pow_le_const_mul_one_add_sum_abs_coord_pow :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : Type) [Fintype ι] (b : Module.Basis ι ℝ E) (i : ℕ),
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : E, ‖x‖ ^ i ≤ K * (1 + ∑ c, |b.coord c x| ^ i) := by sorry
