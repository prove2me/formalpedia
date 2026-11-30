-- Prove2me | Theorems.hex_6a.hex_ae.Thm_section5_qex_oracle_probEvent
-- name    : section5_qex_oracle_probEvent
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T19:58:34.90091+00:00
-- url     : https://prove2.me/theorems/6aae25ae-6361-58c3-9eb7-fabfd1f8f1d0
-- title:
--   Event probabilities of a supplied QEX oracle
-- statement:
--   Let w∈R^n and let U satisfy the finite QEX oracle specification, including preparation of the published QEX state from the all-zero input. For any decidable event P, let p(x) be the finite Gaussian grid weight and L_w(x) append the true negative-label bit. Then $$\operatorname{probEvent}(U|0\rangle,P)=\sum_x\mathbf1_{P(L_w(x))}p(x).$$
-- source:
--   Original auxiliary result supporting Krivcenko, Nguyen and de Wolf, Fast Quantum Algorithms for Learning Linear Threshold Functions, https://arxiv.org/html/2609.40331v3, Section 5; this metadata does not claim the paper states this auxiliary lemma verbatim. Exact formalization: Solutions/Section5QEXMeasurementLaw.lean, lines 49–54.

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_2a.hex_4c.Def_QuantumLTF_Membership_Supplement_probMixed
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_9f.hex_3c.Def_QuantumLTF_Membership_disagree
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_2c.hex_49.Def_QuantumLTF_Membership_ltf
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_a0.hex_b3.Def_Section5Verified_Section5OrientationAmplification
import Mathlib
import Theorems.hex_60.hex_9e.Thm_section5_qex_weighted_measurement
set_option autoImplicit false
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership

theorem section5_qex_oracle_probEvent {n q : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (U : Matrix (Qubits (n*q+1)) (Qubits (n*q+1)) ℂ) (hU : IsQEX (q:=q) w U)
    (P : Qubits (n*q+1) → Prop) [DecidablePred P] :
    probEvent (act U (zeroKet (n*q+1))) P=
      ∑ x : Qubits (n*q), if P (Fin.snoc x (decide (ltf w 0 (gridPoint x)= -1))) then
        section5_qex_distribution n q x else 0 := by sorry
