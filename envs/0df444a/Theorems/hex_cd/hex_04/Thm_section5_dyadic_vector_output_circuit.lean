-- Prove2me | Theorems.hex_cd.hex_04.Thm_section5_dyadic_vector_output_circuit
-- name    : section5_dyadic_vector_output_circuit
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T20:15:44.419686+00:00
-- url     : https://prove2.me/theorems/cd042cf6-f4e7-5dc3-b491-c6d07069521e
-- title:
--   Circuit output for a quantized signed dyadic vector
-- statement:
--   Let N signed (d+1)-bit source integers v_i lie in shared injective data; set r_i=2^(−S)v_i. Let f≤S and S−f+(f+2)≤d+1. Provide pairwise disjoint zero destinations of width f+2 avoiding data. There is a reversible circuit preserving other wires such that, whenever |r_i|≤1, $$\operatorname{readFp}_f(\text{dst}')=Q_f(r),\qquad|C|\le2(f+2)N,$$ with public most-significant-bit decoding.
-- source:
--   Original auxiliary result supporting Krivcenko, Nguyen and de Wolf, Fast Quantum Algorithms for Learning Linear Threshold Functions, https://arxiv.org/html/2609.40331v3, Section 5; this metadata does not claim the paper states this auxiliary lemma verbatim. Exact formalization: Solutions/Section5DyadicVectorOutput.lean, lines 96–108.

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
import Definitions.hex_9f.hex_3c.Def_QuantumLTF_Membership_disagree
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_94.hex_b3.Def_QuantumLTF_Membership_fpVal
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_2c.hex_49.Def_QuantumLTF_Membership_ltf
import Definitions.hex_6f.hex_de.Def_QuantumLTF_Membership_readFp
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_f6.hex_6c.Def_Section5Verified_Section5DyadicBitOutput
import Definitions.hex_ad.hex_db.Def_Section5Verified_Section5DyadicVectorOutput
import Definitions.hex_76.hex_f6.Def_Section5Verified_Section5FixedPointQuantization
import Definitions.hex_69.hex_3a.Def_Section5Verified_Section5SignedDotCircuit
import Definitions.hex_46.hex_66.Def_Section5Verified_Section5SignedFixedPointOutput
import Definitions.hex_f2.hex_cd.Def_Section5Verified_Section5TwosComplement
import Mathlib
import Theorems.hex_c6.hex_c5.Thm_section5_dyadic_floor
import Theorems.hex_c6.hex_7c.Thm_section5_dyadic_vector_bits_circuit
import Theorems.hex_06.hex_39.Thm_section5_quantize_decode
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Thm49Primitives

theorem section5_dyadic_vector_output_circuit {m r N d S f : ℕ}
    (data : Fin r ↪ Fin m) (src : Fin N → Fin (d+1) ↪ Fin r)
    (dst : Fin N → Fin (f+2) ↪ Fin m) (hf : f ≤ S) (hfit : S-f+(f+1+1) ≤ d+1)
    (hpair : ∀ i j, i ≠ j → ∀ e b, dst i e ≠ dst j b)
    (hdata : ∀ i j e, data j ≠ dst i e) :
    ∃ c : Circuit gatesRev m, c.size ≤ 2*(f+2)*N ∧
      ∀ z : Qubits m, (∀ i e, z (dst i e)=false) →
        (∀ i, |section5_signed_dyadic_vector src S (z ∘ data) i| ≤ 1) →
        ∃ z' : Qubits m, act c.unitary (ket z)=ket z' ∧
          (∀ j, (∀ i, j ∉ Set.range (dst i)) → z' j=z j) ∧
          (WithLp.toLp 2 fun i => readFp
            (⟨fun e => dst i e.rev,fun _ _ h => Fin.rev_injective ((dst i).injective h)⟩)
            f z')=section5_quantize_vector f (section5_signed_dyadic_vector src S (z ∘ data)) := by sorry
