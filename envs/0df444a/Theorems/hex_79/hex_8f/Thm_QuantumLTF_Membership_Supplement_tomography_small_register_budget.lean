-- Prove2me | Theorems.hex_79.hex_8f.Thm_QuantumLTF_Membership_Supplement_tomography_small_register_budget
-- name    : QuantumLTF.Membership.Supplement.tomography_small_register_budget
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T22:33:13.080352+00:00
-- url     : https://prove2.me/theorems/798f7083-4352-56a3-a82b-286c64706ccb
-- title:
--   Dimension and copy budget for the finite tomography stage
-- statement:
--   A direction supported on n coordinates needs b equal to the ceiling binary logarithm of n, even if each supplied copy is stored in a register with more wires. At tomography tolerance ε²/1152, the finite estimator’s sample upper bound fits in K whenever K is at least 2304 Cn/ε². Its dimension-dependent confidence is at least eleven twelfths.
-- source:
--   Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, Theorem 5.6, sample and dimension bookkeeping for the tomography stage.

import Mathlib
set_option autoImplicit false

theorem QuantumLTF.Membership.Supplement.tomography_small_register_budget
    (n s K : ℕ) (hn : 2 ≤ n) (hs : n ≤ 2^s)
    (ε C : ℝ) (hε : 0 < ε) (hε' : ε < 1) (hC : 0 < C)
    (hK : 2304*C*(n:ℝ)/ε^2 ≤ K) :
    let b := Nat.clog 2 n
    let τ := ε^2/1152
    1 ≤ b ∧ b ≤ s ∧ n ≤ 2^b ∧ 2^b < 2*n ∧
      0 < τ ∧ τ ≤ 1/2 ∧ C*(2:ℝ)^b/τ ≤ K ∧
      (11:ℝ)/12 ≤ 1-((2:ℝ)^b)⁻¹^100 := by sorry
