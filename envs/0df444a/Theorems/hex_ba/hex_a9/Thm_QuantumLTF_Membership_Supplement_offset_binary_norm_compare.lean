-- Prove2me | Theorems.hex_ba.hex_a9.Thm_QuantumLTF_Membership_Supplement_offset_binary_norm_compare
-- name    : QuantumLTF.Membership.Supplement.offset_binary_norm_compare
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T19:20:24.112593+00:00
-- url     : https://prove2.me/theorems/baa9178b-0416-5914-8dda-a549a11dd0e9
-- title:
--   Exact integer comparison of two fixed-point vector norms
-- statement:
--   Given two vectors in a shared offset-binary encoding, append a constant one to each component and use the explicit signed coefficients to calculate its scaled integer value. Comparing the sums of squared integer components gives exactly the strict comparison of the two vector norms. The difference of squared scores fits in the signed accumulator of the stated width.
-- source:
--   Implementation auxiliary for finite tomography in Haah et al., https://arxiv.org/abs/2302.14066, Appendix C

import Mathlib
import Definitions.hex_94.hex_b3.Def_QuantumLTF_Membership_fpVal
import Definitions.hex_69.hex_3a.Def_Section5Verified_Section5SignedDotCircuit
open QAlgorithms QuantumLTF.Membership

theorem QuantumLTF.Membership.Supplement.offset_binary_norm_compare (n a f : ℕ) (u v : Fin n → Qubits (a+1)) :
    let c : Fin (a+2) → ℤ := Fin.snoc (fun j : Fin (a+1) => (2:ℤ)^(a-j.val)) (-(2:ℤ)^a)
    let L := ∑ i, section5_integer_bit_value c (Fin.snoc (u i) true)^2
    let R := ∑ i, section5_integer_bit_value c (Fin.snoc (v i) true)^2
    let U : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => fpVal (a+1) f (u i))
    let V : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => fpVal (a+1) f (v i))
    (L < R ↔ ‖U‖ < ‖V‖) ∧ (-(2:ℤ)^(2*a+n+1) ≤ L-R ∧ L-R < (2:ℤ)^(2*a+n+1)) := by sorry
