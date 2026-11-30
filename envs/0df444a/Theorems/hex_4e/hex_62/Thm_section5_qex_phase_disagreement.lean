-- Prove2me | Theorems.hex_4e.hex_62.Thm_section5_qex_phase_disagreement
-- name    : section5_qex_phase_disagreement
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T19:59:03.312447+00:00
-- url     : https://prove2.me/theorems/4e62a601-4778-5fc6-9462-4b782bd009f5
-- title:
--   Squared QEX phase distance equals four times label disagreement
-- statement:
--   Let n,q be natural and w,u∈R^n arbitrary. Let Ψ_w and Ψ_u be the normalized finite Gaussian spatial states with phases given by their respective homogeneous threshold labels, using the same grid. If p(z) is the normalized finite Gaussian grid weight, then $$\|\Psi_w-\Psi_u\|_2^2=4\sum_zp(z)\mathbf1_{\operatorname{ltf}_{w,0}(\operatorname{grid}(z))\ne\operatorname{ltf}_{u,0}(\operatorname{grid}(z))}.$$
-- source:
--   Original auxiliary result supporting Krivcenko, Nguyen and de Wolf, Fast Quantum Algorithms for Learning Linear Threshold Functions, https://arxiv.org/html/2609.40331v3, Section 5. Exact formalization: Solutions/Section5OrientationEnergy.lean, lines 68–72.

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_9f.hex_3c.Def_QuantumLTF_Membership_disagree
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_2c.hex_49.Def_QuantumLTF_Membership_ltf
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_b9.hex_72.Def_Section5Verified_Section5DiscretizationLemma
import Definitions.hex_4e.hex_35.Def_Section5Verified_Section5ExamplePhase
import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory QAlgorithms QuantumLTF.Example QuantumLTF.Membership

theorem section5_qex_phase_disagreement {n q : ℕ} (w u : EuclideanSpace ℝ (Fin n)) :
    ‖section5_qex_phase_input w q-section5_qex_phase_input u q‖^2 =
      4*∑ z : Qubits (n*q),
        if ltf w 0 (gridPoint z) ≠ ltf u 0 (gridPoint z) then
          gridWeight z/(∑ x : Qubits (n*q), gridWeight x) else 0 := by sorry
