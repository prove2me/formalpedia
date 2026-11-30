-- Prove2me | Theorems.hex_d0.hex_b8.Thm_GlobalTheory_FinGL_sum_choose_mul_pow_le
-- name    : GlobalTheory.FinGL.sum_choose_mul_pow_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:14:46.84343+00:00
-- url     : https://prove2.me/theorems/d0b85735-0215-5ab1-92a9-2d8c49892cf5
-- title:
--   Fin GL: sum choose mul pow le
-- statement:
--   The Fin GL construction uses the sum choose mul pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumNumBlockSetsMulGammaTwoSidedBounds.lean#L74-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumNumBlockSetsMulGammaTwoSidedBounds.lean#L74-L89

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_19.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumNumBlockSetsMulGammaTwoSidedBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinGL Formalism.L2.DIV Module
open GlobalTheory GlobalTheory.FinGL

theorem GlobalTheory.FinGL.sum_choose_mul_pow_le {x : ℝ} (hx : 0 ≤ x) (r k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (r.choose j : ℝ) * x ^ j ≤ (1 + x) ^ r := by sorry
