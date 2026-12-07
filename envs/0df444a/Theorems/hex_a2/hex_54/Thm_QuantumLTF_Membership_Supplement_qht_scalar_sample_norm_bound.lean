-- Prove2me | Theorems.hex_a2.hex_54.Thm_QuantumLTF_Membership_Supplement_qht_scalar_sample_norm_bound
-- name    : QuantumLTF.Membership.Supplement.qht_scalar_sample_norm_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T01:19:03.725392+00:00
-- url     : https://prove2.me/theorems/a254c07f-917a-563d-a440-2c96804d1cbb
-- title:
--   Uniform scalar Hermite grid quadrature upper bound
-- statement:
--   The squared norm of the sampled one-variable Hermite function on the prescribed power-of-two grid is at most one plus the squared accuracy parameter divided by sixteen. The bound is uniform over the allowed degrees.
-- source:
--   Jain–Iyer–Somma–Bao–Jordan, Efficient Quantum Hermite Transform, arXiv:2510.04929, discrete Hermite quadrature in Section 3.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist

import Definitions.hex_b9.hex_72.Def_Section5Verified_Section5DiscretizationLemma


import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement Classical

theorem QuantumLTF.Membership.Supplement.qht_scalar_sample_norm_bound :
    ∃ Cg : ℝ, 0 < Cg ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∀ k : Fin D, ‖discreteHermiteKet q k‖^2 ≤ 1 + δ^2/16 := by sorry
