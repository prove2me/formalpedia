-- Prove2me | Theorems.hex_6e.hex_f4.Thm_section5_orientation_born_success
-- name    : section5_orientation_born_success
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T21:10:51.123677+00:00
-- url     : https://prove2.me/theorems/6ef41010-ec7a-4c19-a500-922ae2d7dd92
-- title:
--   Conditional Born-probability guarantee for orientation
-- statement:
--   Let n≥1, 2^q≥2^40n², w∈R^n unit, r≠0, 0<ε<1 and min_{s=±1}‖r/‖r‖−sw‖≤ε/6. Let a be a classical basis input and U implement a basis permutation whose readout on a and three correctly labelled examples equals the majority-oriented r. Then, starting from |a⟩⊗QEX_w^⊗3, $$\Pr[\text{readout}\ne0,\ \|\text{readout}/\|\text{readout}\|-w\|\le\varepsilon]\ge27/32.$$
-- source:
--   Original auxiliary result supporting Krivcenko, Nguyen and de Wolf, Fast Quantum Algorithms for Learning Linear Threshold Functions, https://arxiv.org/html/2609.40331v3, Section 5; this metadata does not claim the paper states this auxiliary lemma verbatim. Exact formalization: Solutions/Section5OrientationBornSuccess.lean, lines 38–52. The Gaussian-disagreement foundation is credited to kmehltretter82, accepted Prove2Me submission f5f65d6e-b702-475a-bc3e-8683c2844aa9 (Apache-2.0), copied in Solutions/Section5GaussianDisagreementFoundation.lean.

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
import Definitions.hex_2a.hex_4c.Def_QuantumLTF_Membership_Supplement_probMixed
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
import Definitions.hex_10.hex_19.Def_Section5Verified_Section5OrientationDecision
import Definitions.hex_d1.hex_29.Def_Section5Verified_Section5ThreeQEXMeasurement
import Mathlib
import Theorems.hex_e7.hex_e8.Thm_section5_raw_orientation_success
import Theorems.hex_7b.hex_7a.Thm_section5_three_qex_input_postprocess_probability
set_option autoImplicit false
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership

open Classical in
theorem section5_orientation_born_success {α : Type*} [Fintype α] [DecidableEq α]
    (n q : ℕ) (hn : 1 ≤ n) (hgrid : (2:ℝ)^40*(n:ℝ)^2 ≤ (2:ℝ)^q)
    (w r : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖=1) (hr : r ≠ 0)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) (flip : Bool)
    (hclose : ‖(if flip then -NormedSpace.normalize r else NormedSpace.normalize r)-w‖ ≤ ε/6)
    (a : α)
    (U : Matrix (α × (Qubits (n*q+1) × Qubits (n*q+1) × Qubits (n*q+1)))
      (α × (Qubits (n*q+1) × Qubits (n*q+1) × Qubits (n*q+1))) ℂ)
    (F : Equiv.Perm (α × (Qubits (n*q+1) × Qubits (n*q+1) × Qubits (n*q+1))))
    (hact : ∀ z, act U (ket z)=ket (F z))
    (readout : α × (Qubits (n*q+1) × Qubits (n*q+1) × Qubits (n*q+1)) → EuclideanSpace ℝ (Fin n))
    (hread : ∀ x, readout (F (a,section5_labelled_three_qex_outcome w x))=
      section5_oriented_direction w r x) :
    probEvent (act U (tensorVec (ket a) (section5_three_qex_state (q:=q) w)))
      (fun z => readout z ≠ 0 ∧ ‖NormedSpace.normalize (readout z)-w‖ ≤ ε) ≥ 27/32 := by sorry
