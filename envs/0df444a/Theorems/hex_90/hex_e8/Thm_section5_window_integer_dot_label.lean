-- Prove2me | Theorems.hex_90.hex_e8.Thm_section5_window_integer_dot_label
-- name    : section5_window_integer_dot_label
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T20:10:39.506482+00:00
-- url     : https://prove2.me/theorems/90e810b6-8115-42f2-816f-d60a66390ce0
-- title:
--   Windowed threshold label as an integer-dot sign
-- statement:
--   Let u_i be (a+1)-bit fixed-point coefficients with fractional precision f, let z encode n q-bit grid coordinates, and let s,b satisfy s+b+1≤q−1. Let W extract the centered middle-bit window with parameters 2^s,2^b and grid spacing √(4π/2^q), and let D(u,z) be the resulting integer dot product defined in the source. Then $$\operatorname{ltf}_{\operatorname{fp}_f(u),0}(W\operatorname{grid}(z))=\operatorname{sgn}(D(u,z)).$$
-- source:
--   Original auxiliary result supporting Krivcenko, Nguyen and de Wolf, Fast Quantum Algorithms for Learning Linear Threshold Functions, https://arxiv.org/html/2609.40331v3, Section 5; this metadata does not claim the paper states this auxiliary lemma verbatim. Exact formalization: Solutions/Section5WindowDotIdentity.lean, lines 62–67.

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
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_f5.hex_66.Def_Section5Verified_Section5GridIsometry
import Definitions.hex_7f.hex_8c.Def_Section5Verified_Section5GridPhaseMatchesQEX
import Definitions.hex_e3.hex_73.Def_Section5Verified_Section5IntegerOrientation
import Definitions.hex_65.hex_97.Def_Section5Verified_Section5MiddleBits
import Definitions.hex_a4.hex_6f.Def_Section5Verified_Section5RealWindow
import Definitions.hex_69.hex_3a.Def_Section5Verified_Section5SignedDotCircuit
import Definitions.hex_b2.hex_f3.Def_Section5Verified_Section5SignedWindow
import Definitions.hex_f2.hex_cd.Def_Section5Verified_Section5TwosComplement
import Definitions.hex_33.hex_39.Def_Section5Verified_Section5WindowDotIdentity
import Mathlib
import Theorems.hex_8d.hex_67.Thm_section5_middle_bits_twos_decoder
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership QuantumLTF.Example Thm49Primitives

theorem section5_window_integer_dot_label {n q a : ℕ} (f : ℕ)
    (u : Fin n → Qubits (a+1)) (z : Qubits (n*q))
    (s b : ℕ) (h : s+(b+1) ≤ q-1) :
    ltf (WithLp.toLp 2 (fun i => fpVal (a+1) f (u i))) 0
      (section5_real_window_vec ((2:ℤ)^s) ((2:ℤ)^b) (gridSpacing (2^q)) (gridPoint z))=
        sgn (section5_window_integer_dot u z s b h : ℝ) := by sorry
