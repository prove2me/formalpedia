-- Prove2me | Theorems.hex_66.hex_6f.Thm_GlobalTheory_FinOrd_eq_one_of_pow_eq_one_of_charpoly
-- name    : GlobalTheory.FinOrd.eq_one_of_pow_eq_one_of_charpoly
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T17:56:55.024731+00:00
-- url     : https://prove2.me/theorems/666f2879-19f6-4041-8450-6d3146bc525c
-- title:
--   Fin Ord: eq one of pow eq one of charpoly
-- statement:
--   The Fin Ord construction uses the eq one of pow eq one of charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOneOfPowEqOneOfCharpoly.lean#L7-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOneOfPowEqOneOfCharpoly.lean#L7-L28

import Mathlib
import Definitions.hex_1c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOneOfPowEqOneOfCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.FinOrd

theorem GlobalTheory.FinOrd.eq_one_of_pow_eq_one_of_charpoly (K : Type) [Field K] [CharZero K] (N : ℕ)
    (M : Matrix (Fin N) (Fin N) K) (h : ∃ m : ℕ, 0 < m ∧ M ^ m = 1)
    (hc : M.charpoly = (X - 1) ^ N) : M = 1 := by sorry
