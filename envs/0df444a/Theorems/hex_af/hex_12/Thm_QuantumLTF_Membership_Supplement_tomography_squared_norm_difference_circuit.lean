-- Prove2me | Theorems.hex_af.hex_12.Thm_QuantumLTF_Membership_Supplement_tomography_squared_norm_difference_circuit
-- name    : QuantumLTF.Membership.Supplement.tomography_squared_norm_difference_circuit
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T17:50:04.555514+00:00
-- url     : https://prove2.me/theorems/af124074-edd2-5df9-bdce-c77a88d4f337
-- title:
--   A reversible accumulator for the difference of squared component norms
-- statement:
--   Given two real integer vectors encoded by the same weighted binary representation, a reversible Boolean circuit adds their difference of squared norms into a modular accumulator and preserves all other bits. The gate bound is quadratic in the component bit width and linear in the coordinate count. This is the arithmetic primitive for selecting the larger raw real or imaginary tomography component.
-- source:
--   Supporting circuit for the finite arithmetic in the proof of Theorem 5.6, Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3. Uses the proved Section 5 signed integer dot-product circuit.

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_69.hex_3a.Def_Section5Verified_Section5SignedDotCircuit

open QAlgorithms QuantumLTF.Membership Thm49Primitives
set_option autoImplicit false

theorem QuantumLTF.Membership.Supplement.tomography_squared_norm_difference_circuit
    {m n a w : ℕ} (c : Fin a → ℤ)
    (u v : Fin n → Fin a → Fin m)
    (p : Fin w ↪ Fin m) (anc : Fin (w+1) ↪ Fin m) (t : Fin m)
    (hpa : ∀ i j, p i ≠ anc j) (htp : t ∉ Set.range p) (hta : ∀ j, t ≠ anc j)
    (hut : ∀ i j, u i j ≠ t) (hvt : ∀ i j, v i j ≠ t)
    (hup : ∀ i j, u i j ∉ Set.range p) (hvp : ∀ i j, v i j ∉ Set.range p) :
    ∃ C : Circuit gatesRev m, C.size ≤ 2*(16*w+6)*(n*a*a) ∧
      ∀ z : Qubits m, z t = false → (∀ j, z (anc j) = false) →
        ∃ z' : Qubits m, act C.unitary (ket z) = ket z' ∧
          (∀ j, j ∉ Set.range p → z' j = z j) ∧
          (bitsToNatLSB (z' ∘ p) : ZMod (2^w)) =
            (bitsToNatLSB (z ∘ p) : ZMod (2^w)) +
              ((∑ i : Fin n, section5_integer_bit_value c (z ∘ u i)^2) -
                (∑ i : Fin n, section5_integer_bit_value c (z ∘ v i)^2) : ℤ) := by sorry
