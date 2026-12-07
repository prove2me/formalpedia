-- Prove2me | Theorems.hex_bd.hex_d7.Thm_QuantumLTF_Membership_Supplement_qht_tag_degree_clean
-- name    : QuantumLTF.Membership.Supplement.qht_tag_degree_clean
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-04T17:28:04.809291+00:00
-- url     : https://prove2.me/theorems/bdd7fea9-f0e0-5a13-ae94-83451fe39d78
-- title:
--   Coherent Hermite degree estimation with clean phase-estimation scratch
-- statement:
--   From a superposition of sampled Hermite eigenfunctions, coherently compute the degree into a separate register, restore the phase-estimation work registers, and put the samples on the second register. This forward isometry on the Hermite band is the adjoint of clean degree erasure.
-- source:
--   Jain–Iyer–Somma–Bao–Jordan, Efficient Quantum Hermite Transform, arXiv:2510.04929, Lemma 27.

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

theorem QuantumLTF.Membership.Supplement.qht_tag_degree_clean :
    ∃ Cg Cs : ℝ, 0 < Cg ∧ 0 < Cs ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a → ∃ W : Circuit gates12 (q+(q+a)),
          (W.size : ℝ) ≤ Cs*Real.log ((2:ℝ)^q)^3*Real.log (1/δ) ∧
          ∀ c : Fin D → ℂ, (∑ k, ‖c k‖^2) = 1 →
            let tagged := ∑ k : Fin D, c k • (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
                (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
                discreteHermiteKet q k (fun j => z (Fin.natAdd q (j.castAdd a))) else 0)
            let erased := ∑ k : Fin D, c k • (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if ∀ j : Fin (q+a), z (Fin.natAdd q j) = false then
                discreteHermiteKet q k (z ∘ Fin.castAddEmb (q+a)) else 0)
            ‖act W.unitary erased - tagged‖ ≤ δ/2 := by sorry
