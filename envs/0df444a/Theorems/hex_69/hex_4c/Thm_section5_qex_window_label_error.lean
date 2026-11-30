-- Prove2me | Theorems.hex_69.hex_4c.Thm_section5_qex_window_label_error
-- name    : section5_qex_window_label_error
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T20:37:08.379179+00:00
-- url     : https://prove2.me/theorems/694cda78-2ff7-5baa-8564-c1dd47ab847b
-- title:
--   Window truncation error for Gaussian grid labels
-- statement:
--   Let n,q be natural numbers, q>0, M=2^q≥128n², u a real unit vector, and P,H positive integers. Put δ=√(4π/M), and let W be the centered real-window map of period parameter P and height H in the source. For normalized Gaussian grid Z, $$\Pr[\operatorname{sgn}\langle u,Z\rangle\ne\operatorname{sgn}\langle u,WZ\rangle]\le\sqrt{8n/M}+2ne^{-(\delta HP-\delta)^2/2}+\frac{2\delta(P+2)\sqrt n}{\sqrt{2\pi}}+8n\sqrt{32/M}+4\sqrt{2n}e^{-\pi M/4}.$$
-- source:
--   Original auxiliary result supporting Krivcenko, Nguyen and de Wolf, Fast Quantum Algorithms for Learning Linear Threshold Functions, https://arxiv.org/html/2609.40331v3, Section 5; this metadata does not claim the paper states this auxiliary lemma verbatim. Exact formalization: Solutions/Section5WindowQEXError.lean, lines 73–84.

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
import Definitions.hex_f5.hex_66.Def_Section5Verified_Section5GridIsometry
import Definitions.hex_a4.hex_6f.Def_Section5Verified_Section5RealWindow
import Definitions.hex_b2.hex_f3.Def_Section5Verified_Section5SignedWindow
import Mathlib
import Theorems.hex_5a.hex_96.Thm_section5_coordinate_approximation_norm
import Theorems.hex_90.hex_92.Thm_section5_gaussian_cube_tail
import Theorems.hex_33.hex_26.Thm_section5_gaussian_inner_strip
import Theorems.hex_d6.hex_89.Thm_section5_qex_gaussian_probability_transfer
import Theorems.hex_5b.hex_c4.Thm_section5_real_window_error
import Theorems.hex_cf.hex_a7.Thm_section5_roundCoord_error
import Theorems.hex_5e.hex_52.Thm_section5_rounding_label_probability
set_option autoImplicit false
open MeasureTheory ProbabilityTheory QAlgorithms QuantumLTF.Example QuantumLTF.Membership

open Classical in
theorem section5_qex_window_label_error {n q : ℕ} (hq : 0 < q)
    (hsize : 128*(n:ℝ)^2 ≤ (2:ℝ)^q)
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖=1)
    (P H : ℤ) (hP : 0 < P) (hH : 0 < H) :
    (∑ z : Qubits (n*q),
      if ltf u 0 (gridPoint z) ≠
          ltf u 0 (section5_real_window_vec P H (gridSpacing (2^q)) (gridPoint z)) then
        gridWeight z/(∑ y : Qubits (n*q), gridWeight y) else 0) ≤
      Real.sqrt (8*n/(2:ℝ)^q)+
      2*n*Real.exp (-(gridSpacing (2^q)*H*P-gridSpacing (2^q))^2/2)+
      2*((gridSpacing (2^q)*(P+2))*Real.sqrt n)/Real.sqrt (2*Real.pi)+
      (8*n*Real.sqrt (32/(2:ℝ)^q)+4*Real.sqrt (2*n)*Real.exp (-Real.pi*(2:ℝ)^q/4)) := by sorry
