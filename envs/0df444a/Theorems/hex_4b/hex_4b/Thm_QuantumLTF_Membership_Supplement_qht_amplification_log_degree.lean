-- Prove2me | Theorems.hex_4b.hex_4b.Thm_QuantumLTF_Membership_Supplement_qht_amplification_log_degree
-- name    : QuantumLTF.Membership.Supplement.qht_amplification_log_degree
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-07T10:42:28.201489+00:00
-- url     : https://prove2.me/theorems/4b4b68a9-e170-5a26-8737-544287f90835
-- title:
--   Logarithmic degree for phase-sensitive fixed-point amplification
-- statement:
--   For a fixed positive singular-value threshold choose the degree using the geometric tail of the bounded odd integral polynomial. Rounding its order upward preserves the requested deficit and costs a constant times log(1/delta).
-- source:
--   Hermite circuit formalization for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
import Definitions.hex_d5.hex_1c.Def_QAlgorithms_Defs_Hamiltonian
import Theorems.hex_16.hex_f6.Thm_QuantumLTF_Membership_Supplement_qht_amplification_odd_polynomial
open Polynomial QAlgorithms QuantumLTF.Membership.Supplement
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem QuantumLTF.Membership.Supplement.qht_amplification_log_degree {b : ℝ} (hb : 0 < b) (hb₁ : b < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ < 1/2 →
      ∃ (m : ℕ) (p : ℝ[X]),
        ((2*m+1:ℕ):ℝ) ≤ C*Real.log (1/δ) ∧ p.natDegree = 2*m+1 ∧
        HasParity (p.map Complex.ofRealHom) (2*m+1) ∧
        (∀ x ∈ Set.Icc (-1:ℝ) 1, |p.eval x| ≤ 1) ∧
        ∀ x ∈ Set.Icc b 1, 1-p.eval x ≤ δ^2/2048 := by sorry
