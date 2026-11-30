-- Prove2me | Theorems.hex_c5.hex_ec.Thm_Section5DecoderLayout_canonical_powered_decoder
-- name    : Section5DecoderLayout.canonical_powered_decoder
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T20:39:59.047957+00:00
-- url     : https://prove2.me/theorems/c5ec9257-661f-5b89-8db3-732e47d81166
-- title:
--   Canonical conditional decoder for an existing matrix power
-- statement:
--   Let n=N+1 and f≤(q+1)(K+1), (q+1)(K+1)+2≤b+1. On the canonical width(N,K,b,f) layout there exists a reversible circuit with the explicit decoder gate bound in the source. For a clean layout whose last stage already contains M^(K+1), assume L=2^(−q)op(M) self-adjoint, 0<ε<1, 2^(K+1)≥800n/ε and 2^f≥144n²4^(K+1)/ε. Whenever real unit w satisfies ‖L−ww*‖≤ε/2000, its public decoded output v obeys $$v\ne0,\qquad\min_{s\in\{\pm1\}}\|v/\|v\|-sw\|\le\varepsilon/6.$$ This is conditional on the supplied powered matrix and proximity estimate.
-- source:
--   Original auxiliary result supporting Krivcenko, Nguyen and de Wolf, Fast Quantum Algorithms for Learning Linear Threshold Functions, https://arxiv.org/html/2609.40331v3, Section 5; this metadata does not claim the paper states this auxiliary lemma verbatim. Exact formalization: Solutions/Section5CanonicalPoweredDecoder.lean, lines 35–55. Arithmetic dependencies reuse Robin Kothari’s accepted proof, Prove2Me submission 0ac99132-8635-4775-91de-dd0ad0e55353 (Apache-2.0), in Solutions/Section5LcgArithmeticFoundation.lean; that copied foundation is not a new contribution.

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
import Definitions.hex_88.hex_d1.Def_Section5Verified_Section5CanonicalPoweredDecoder
import Definitions.hex_9c.hex_cc.Def_Section5Verified_Section5DecoderLayout
import Definitions.hex_8b.hex_da.Def_Section5Verified_Section5DecoderLayoutLaws
import Definitions.hex_7e.hex_0b.Def_Section5Verified_Section5ExactMatrixPowerCircuit
import Definitions.hex_00.hex_94.Def_Section5Verified_Section5IntegerMatrixBounds
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Definitions.hex_f8.hex_33.Def_Section5Verified_Section5PhaseRecovery
import Definitions.hex_15.hex_8d.Def_Section5Verified_Section5PoweredMatrixDecoder
import Definitions.hex_02.hex_af.Def_Section5Verified_Section5ScoredColumnMatrix
import Mathlib
import Theorems.hex_08.hex_d8.Thm_Section5DecoderLayout_record_matrix_read
import Theorems.hex_7b.hex_87.Thm_Section5DecoderLayout_records_columnLabel
import Theorems.hex_9d.hex_e1.Thm_Section5DecoderLayout_records_disjoint
import Theorems.hex_1b.hex_8f.Thm_section5_powered_matrix_decoder_circuit
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Thm49Primitives InnerProductSpace
namespace Section5DecoderLayout
end Section5DecoderLayout
open Section5DecoderLayout

theorem Section5DecoderLayout.canonical_powered_decoder (N K b f q : ℕ)
    (hf : f ≤ (q+1)*(K+1)) (hfit : (q+1)*(K+1)+2 ≤ b+1) :
    ∃ c : Circuit gatesRev (Section5DecoderLayout.width N K b f),
      c.size ≤
        (((16*(2*(N+1)+b+b+1)+6)*(((N+1)+(N+1))*(b+1)*(b+1)))*(N+1)+
          (16*(2*(N+1)+b+b+1)+1+7*(Section5DecoderLayout.recordWidth N b))*N)+
        ((16*((N+1)+b+b+1+1)+6)*(((N+1)+(N+1))*(b+1)*(b+1))+
          7*((N+1)*(b+1))+2*(f+2)*(N+1)) ∧
      ∀ z : Qubits (Section5DecoderLayout.width N K b f), Section5DecoderLayout.Clean z →
      ∀ M : Section5IntegerMatrix (N+1), IsSelfAdjoint (M.dyadicOperator q) →
        section5_signed_matrix_read (Section5DecoderLayout.matrix (f:=f) (Fin.last K)) z=M.power (K+1) →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        800*((N+1:ℕ):ℝ)/ε ≤ (2:ℝ)^(K+1) →
        144*((N+1:ℕ):ℝ)^2*(4:ℝ)^(K+1)/ε ≤ (2:ℝ)^f →
      ∀ w : EuclideanSpace ℝ (Fin (N+1)), ‖w‖=1 →
        ‖M.dyadicOperator q-rankOne ℂ (section5_complexify w) (section5_complexify w)‖ ≤ ε/2000 →
        ∃ z' : Qubits (Section5DecoderLayout.width N K b f), act c.unitary (ket z)=ket z' ∧
          let v : EuclideanSpace ℝ (Fin (N+1)) := WithLp.toLp 2 fun i => readFp
            (⟨fun e => Section5DecoderLayout.output N K b f i e.rev,
              fun _ _ h => Fin.rev_injective ((Section5DecoderLayout.output N K b f i).injective h)⟩) f z'
          v ≠ 0 ∧ (‖NormedSpace.normalize v-w‖ ≤ ε/6 ∨ ‖NormedSpace.normalize v+w‖ ≤ ε/6) := by sorry
