-- Prove2me | Theorems.hex_bd.hex_ed.Thm_QuantumLTF_Membership_Supplement_pre_orientation_quantum_gate_budget
-- name    : QuantumLTF.Membership.Supplement.pre_orientation_quantum_gate_budget
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T00:55:32.77902+00:00
-- url     : https://prove2.me/theorems/bded4721-d1fc-5b9c-aee3-e5b8b5b1e690
-- title:
--   Gate bound after choosing the binary tomography width and tolerance
-- statement:
--   For the minimal binary width and accuracy squared divided by 1152, the finite selection gate bound implies the stated n over accuracy squared bound times one logarithmic accuracy factor and the given logarithmic dimension power.
-- source:
--   Circuit layout auxiliary for Krivcenko, Nguyen and de Wolf, https://arxiv.org/html/2609.40331v3, Theorems 5.6 and 5.8

import Mathlib
set_option autoImplicit false

open Classical in
theorem QuantumLTF.Membership.Supplement.pre_orientation_quantum_gate_budget (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ m g : ℕ,
        let b := Nat.clog 2 n
        let τ := ε^2/1152
        (m:ℝ) ≤ C*(2:ℝ)^b/τ →
        (g:ℝ) ≤ C*(m:ℝ)*(b+1)^k*(1+Real.log (1/τ)) →
        (g:ℝ) ≤ C'*(n/ε^2)*(1+Real.log (1/ε))*Real.log n^k := by sorry
