-- Prove2me | Theorems.hex_cc.hex_34.Thm_QuantumLTF_Membership_Supplement_qht_phase_filter_circuit
-- name    : QuantumLTF.Membership.Supplement.qht_phase_filter_circuit
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-07T10:42:14.442394+00:00
-- url     : https://prove2.me/theorems/cc34d4f9-ff78-5bf3-96fa-08d6bea59ec8
-- title:
--   Coherent Hermite degree filter with exponentially small residual
-- statement:
--   Construct the q-step clock and mark each degree by its exact Fourier character. The centered oscillator approximation bounds each controlled step by the same exponential. The unitary hybrid proves the q-fold bound for all degrees in the low band.
-- source:
--   Hermite circuit formalization for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
import Definitions.hex_f4.hex_89.Def_Section5Verified_Section5OscillatorFactors
import Theorems.hex_b6.hex_5a.Thm_section5_elementary_qft
import Theorems.hex_2e.hex_80.Thm_QuantumLTF_Membership_Supplement_qht_controlled_eigenphase
import Theorems.hex_8d.hex_fc.Thm_QuantumLTF_Membership_Supplement_qht_controlled_clock_layout
import Theorems.hex_84.hex_1d.Thm_QuantumLTF_Membership_Supplement_qht_clock_register_embedding
import Theorems.hex_3a.hex_ef.Thm_QuantumLTF_Membership_Supplement_qht_sample_clock_swap
import Theorems.hex_4b.hex_81.Thm_QuantumLTF_Membership_Supplement_qht_clock_inverse_fourier_column
open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement QuantumLTF.Example Thm49Primitives
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem QuantumLTF.Membership.Supplement.qht_phase_filter_circuit :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ q a : ℕ, 0 < q →
        ∃ C : Circuit gates12 (q+(q+a)), C.size ≤ 79*q^3 ∧
          ∀ k : ℕ, k < 2^q → (k:ℝ) ≤ ((2:ℝ)^q)^(4/9:ℝ) →
            let tagged := (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
                (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
                discreteHermiteKet q k (fun j => z (Fin.natAdd q (j.castAdd a))) else 0)
            let erased := (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if ∀ j : Fin (q+a), z (Fin.natAdd q j) = false then
                discreteHermiteKet q k (z ∘ Fin.castAddEmb (q+a)) else 0)
            ‖act C.unitary erased-tagged‖ ≤ (q:ℝ)*B*Real.exp (-c*(2:ℝ)^q) := by sorry
