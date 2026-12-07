-- Prove2me | Theorems.hex_5b.hex_1c.Thm_QuantumLTF_Membership_Supplement_qht_tagged_sample_norm_bound
-- name    : QuantumLTF.Membership.Supplement.qht_tagged_sample_norm_bound
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-05T23:18:20.458275+00:00
-- url     : https://prove2.me/theorems/5b1c68c9-815c-5348-92e8-dd2450a82e59
-- title:
--   Squared-norm bound for the tagged sampled Hermite vector
-- statement:
--   On the prescribed power-of-two grid, the tagged sampled Hermite vector has squared norm at most one plus a constant times the square of the accuracy parameter. The estimate is uniform over the allowed degrees and over any zero-padded workspace.
-- source:
--   Jain–Iyer–Somma–Bao–Jordan, Efficient Quantum Hermite Transform, arXiv:2510.04929, quadrature and sampled Hermite estimates.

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

theorem QuantumLTF.Membership.Supplement.qht_tagged_sample_norm_bound :
    ∃ Cg : ℝ, 0 < Cg ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∀ a : ℕ, ∀ k : Fin D,
            let tagged := (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
                (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
                discreteHermiteKet q k (fun j => z (Fin.natAdd q (j.castAdd a))) else 0)
            ‖tagged‖^2 ≤ 1 + δ^2/16 := by sorry
