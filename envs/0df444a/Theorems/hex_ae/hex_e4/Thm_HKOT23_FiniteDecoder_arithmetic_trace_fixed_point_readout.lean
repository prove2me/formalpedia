-- Prove2me | Theorems.hex_ae.hex_e4.Thm_HKOT23_FiniteDecoder_arithmetic_trace_fixed_point_readout
-- name    : HKOT23.FiniteDecoder.arithmetic_trace_fixed_point_readout
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T00:55:50.562562+00:00
-- url     : https://prove2.me/theorems/aee49d21-5a19-571f-a7c5-d52249abb846
-- title:
--   Boolean fixed-point output from a safe integer trace
-- statement:
--   Lower a safe signed-word program to a Boolean circuit and expose any designated shifted output registers in big-endian offset-binary order. The circuit has the stated quadratic overhead per word instruction and the fixed-point outputs are exact.
-- source:
--   Finite tomography implementation for Haah et al., https://arxiv.org/abs/2302.14066, Appendix C

import Definitions.hex_94.hex_b3.Def_QuantumLTF_Membership_fpVal
import Definitions.hex_6b.hex_d9.Def_Section5Verified_HermiteWordCircuit
import Theorems.hex_ea.hex_4f.Thm_QuantumLTF_Membership_Supplement_qht_arithmetic_word_add
import Theorems.hex_d2.hex_d2.Thm_QuantumLTF_Membership_Supplement_qht_arithmetic_word_div
import Theorems.hex_23.hex_e4.Thm_QuantumLTF_Membership_Supplement_qht_arithmetic_word_other
set_option autoImplicit false
open QuantumLTF.Membership
open QAlgorithms HermiteWordCircuit HermiteWordCircuit.Prefix
open QuantumLTF.Membership.Supplement Section5Verified.HermiteArithmetic

open Classical in
theorem HKOT23.FiniteDecoder.arithmetic_trace_fixed_point_readout {n J : ℕ} (r f : ℕ) (hr : 3 ≤ r) (P : Prefix n)
    (zero one : Wire P) (regs : WordState P (r*2)) (code : List Instruction)
    (register : Fin J → ℕ) (value : Qubits n → Fin J → ℤ)
    (hz : ∀ x : Qubits n, P.bit x zero = false)
    (ho : ∀ x : Qubits n, P.bit x one = true)
    (safe_code : ∀ x : Qubits n,
      let u := fun j => signedValue (P.bit x ∘ regs j)
      safe (r*2) u code ∧ ∀ j,
        -(2:ℤ)^(r*2-1) ≤ value x j ∧
        run u code (register j) = value x j + (2:ℤ)^(r*2-1)) :
    ∃ (C : BoolCircuit n (J*(r*2))) (out : Fin J → Fin (r*2) ↪ Fin (J*(r*2))),
      C.WellFormed ∧ C.size ≤ P.gates.length+64*(r*2+1)^2*code.length ∧
        ∀ x j, fpVal (r*2) f (C.eval x ∘ out j) = (value x j:ℝ)/(2:ℝ)^f := by sorry
