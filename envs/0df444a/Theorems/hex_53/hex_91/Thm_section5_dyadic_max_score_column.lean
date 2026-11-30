-- Prove2me | Theorems.hex_53.hex_91.Thm_section5_dyadic_max_score_column
-- name    : section5_dyadic_max_score_column
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T20:04:16.887739+00:00
-- url     : https://prove2.me/theorems/539199f8-af45-554f-86f5-73b7f66d0e36
-- title:
--   Integer scores select a maximum dyadic powered column
-- statement:
--   Let A be a complex integer n×n matrix, q,t natural, and j maximize the squared complex column score of A^t. With L=2^(−q)op(A), $$\forall i:\quad\|L^t e_i\|\le\|L^t e_j\|.$$
-- source:
--   Original auxiliary result supporting Krivcenko, Nguyen and de Wolf, Fast Quantum Algorithms for Learning Linear Threshold Functions, https://arxiv.org/html/2609.40331v3, Section 5; this metadata does not claim the paper states this auxiliary lemma verbatim. Exact formalization: Solutions/Section5IntegerSpectralBridge.lean, lines 91–94.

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
import Definitions.hex_00.hex_94.Def_Section5Verified_Section5IntegerMatrixBounds
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Definitions.hex_00.hex_ae.Def_Section5Verified_Section5PowerColumnRecovery
import Definitions.hex_57.hex_d1.Def_Section5Verified_Section5RationalReconstruction
import Mathlib
import Theorems.hex_2d.hex_68.Thm_section5_integer_power_operator
import Theorems.hex_d2.hex_11.Thm_section5_rational_column_score
set_option autoImplicit false
open ContinuousLinearMap InnerProductSpace

theorem section5_dyadic_max_score_column {n : ℕ} (A : Section5IntegerMatrix n)
    (q t : ℕ) (j : Fin n) (hmax : ∀ i, (A.power t).columnScore i ≤ (A.power t).columnScore j) :
    ∀ i, ‖(A.dyadicOperator q^t) (section5_coordinate_ket i)‖ ≤
      ‖(A.dyadicOperator q^t) (section5_coordinate_ket j)‖ := by sorry
