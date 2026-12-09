-- Prove2me | Theorems.hex_b9.hex_57.Thm_QuantumLTF_Membership_Supplement_pre_orientation_classical_gate_budget
-- name    : QuantumLTF.Membership.Supplement.pre_orientation_classical_gate_budget
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T11:21:46.593075+00:00
-- url     : https://prove2.me/theorems/b9578a18-3ede-57f6-a0bd-33fd6b59b6d0
-- title:
--   Polynomial classical gate budget for pre-orientation and orientation
-- statement:
--   The finite decoder, component comparator and final orientation gate bounds together are a polynomial in the accuracy and dimension parameters.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib

open Classical in
theorem QuantumLTF.Membership.Supplement.pre_orientation_classical_gate_budget (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ k' : ℕ,
      ∀ (n a d S : ℕ) (ε : ℝ), 2 ≤ n → 0 < ε → ε < 1 → 1 ≤ d → d ≤ 2*n →
        let D := (d:ℝ)/(ε^2/1152)
        (S:ℝ) ≤ C*D^k → (a:ℝ) ≤ C*(1+Real.log D)^k →
        (((1+S + (2*(16*(2*a+n+2)+6)*(n*(a+2)*(a+2)) + 3*(n*(a+1)))) : ℕ):ℝ) +
          (((128*(n+a+34)^4+1)*3+3+19*(a+2)*n : ℕ):ℝ) ≤ C'*((n:ℝ)/ε)^k' := by sorry
