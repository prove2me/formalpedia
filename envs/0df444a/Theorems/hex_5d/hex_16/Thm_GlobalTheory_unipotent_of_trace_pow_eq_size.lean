-- Prove2me | Theorems.hex_5d.hex_16.Thm_GlobalTheory_unipotent_of_trace_pow_eq_size
-- name    : GlobalTheory.unipotent_of_trace_pow_eq_size
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:09:20.96082+00:00
-- url     : https://prove2.me/theorems/5d168a7d-b5eb-4d2a-a78d-abd1cf2955f7
-- title:
--   Global Theory: unipotent of trace pow eq size
-- statement:
--   The Global Theory construction uses the unipotent of trace pow eq size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentOfTracePowEqSize.lean#L33-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentOfTracePowEqSize.lean#L33-L51

import Mathlib
import Definitions.hex_21.hex_e0.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_UniNilp
import Definitions.hex_a6.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentOfTracePowEqSize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Real
open GlobalTheory

theorem GlobalTheory.unipotent_of_trace_pow_eq_size (K : Type) [Field K] [CharZero K] (n : ℕ)
    (A : Matrix (Fin n) (Fin n) K)
    (h : ∀ j, 1 ≤ j → j ≤ n → (A ^ j).trace = n) :
    A.charpoly = (Polynomial.X - 1) ^ n ∧ (A - 1) ^ n = 0 := by sorry
