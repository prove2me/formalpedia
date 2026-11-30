-- Prove2me | Theorems.hex_c4.hex_14.Thm_section5_exact_integer_matrix_power_circuit
-- name    : section5_exact_integer_matrix_power_circuit
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T20:30:17.254511+00:00
-- url     : https://prove2.me/theorems/c4144416-3697-5b8c-bbdf-b11d7205bcde
-- title:
--   Exact bounded integer matrix-power circuit
-- statement:
--   Let n≤2^c, (K+1)(a+c+1)<b, and let K+1 pairwise disjoint complex matrix stages have signed component width b+1. Separate them from clean (b+2)-bit workspace and a zero temporary bit. If stage 0 encodes A with every real and imaginary component bounded by 2^a and later stages are zero, a reversible circuit computes $$\operatorname{read}(p_K')=A^{K+1},\qquad|C|\le88n^3(b+1)^3K,$$ restores workspace and temporary bit, and preserves wires outside the later stages.
-- source:
--   Original auxiliary result supporting Krivcenko, Nguyen and de Wolf, Fast Quantum Algorithms for Learning Linear Threshold Functions, https://arxiv.org/html/2609.40331v3, Section 5; this metadata does not claim the paper states this auxiliary lemma verbatim. Exact formalization: Solutions/Section5ExactMatrixPowerCircuit.lean, lines 43–59. Arithmetic dependencies reuse Robin Kothari’s accepted proof, Prove2Me submission 0ac99132-8635-4775-91de-dd0ad0e55353 (Apache-2.0), in Solutions/Section5LcgArithmeticFoundation.lean; that copied foundation is not a new contribution.

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_d2.hex_05.Def_QuantumLTF_Membership_Supplement_bitonicTrace54
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_c2.hex_8b.Def_QuantumLTF_Membership_Supplement_lcgSym54ArithV2
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_94.hex_b3.Def_QuantumLTF_Membership_fpVal
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_3c.hex_cb.Def_Section5Verified_Section5ComplexMatrixCircuit
import Definitions.hex_7e.hex_0b.Def_Section5Verified_Section5ExactMatrixPowerCircuit
import Definitions.hex_00.hex_94.Def_Section5Verified_Section5IntegerMatrixBounds
import Definitions.hex_ba.hex_0f.Def_Section5Verified_Section5ModularMatrixPowers
import Definitions.hex_69.hex_3a.Def_Section5Verified_Section5SignedDotCircuit
import Definitions.hex_f2.hex_cd.Def_Section5Verified_Section5TwosComplement
import Mathlib
import Theorems.hex_99.hex_b5.Thm_section5_fixed_width_matrix_power_circuit
import Theorems.hex_f4.hex_23.Thm_section5_integer_matrix_bit_bound
import Theorems.hex_d1.hex_32.Thm_section5_integer_matrix_residue_power
import Theorems.hex_93.hex_05.Thm_section5_twos_complement_decode_mod
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Thm49Primitives

theorem section5_exact_integer_matrix_power_circuit {m n b K a c : ℕ}
    (hn : n ≤ 2^c) (hwidth : (K+1)*(a+c+1) < b)
    (p : Fin (K+1) → Fin (2*n*n) → Fin (b+1) ↪ Fin m)
    (anc : Fin (b+1+1) ↪ Fin m) (t : Fin m)
    (hcomponents : ∀ s i j, i ≠ j → ∀ e f, p s i e ≠ p s j f)
    (hstages : ∀ s v, s ≠ v → ∀ i j e f, p s i e ≠ p v j f)
    (hpa : ∀ s i e j, p s i e ≠ anc j) (hpt : ∀ s i e, p s i e ≠ t)
    (hta : ∀ j, t ≠ anc j) :
    ∃ circ : Circuit gatesRev m, circ.size ≤ (88*n^3*(b+1)^3)*K ∧
      ∀ z : Qubits m, z t=false → (∀ j, z (anc j)=false) →
        (∀ s : Fin (K+1), 0 < s.val → ∀ i e, z (p s i e)=false) →
        (section5_signed_matrix_read (p 0) z).Bounded ((2:ℤ)^a) →
        ∃ z' : Qubits m, act circ.unitary (ket z)=ket z' ∧
          section5_signed_matrix_read (p (Fin.last K)) z'=
            (section5_signed_matrix_read (p 0) z).power (K+1) ∧
          z' t=false ∧ (∀ j, z' (anc j)=false) ∧
          ∀ j, (∀ s : Fin K, ∀ i, j ∉ Set.range (p s.succ i)) → z' j=z j := by sorry
