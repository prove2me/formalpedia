-- Prove2me | Theorems.hex_d1.hex_d7.Thm_QuantumLTF_Membership_Supplement_qht_prepare_tagged_basis
-- name    : QuantumLTF.Membership.Supplement.qht_prepare_tagged_basis
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-05T21:33:55.560527+00:00
-- url     : https://prove2.me/theorems/d1d729fd-6d9e-5e13-98ac-5ab300099821
-- title:
--   Tagged grid Hermite preparation from each degree with exact tag preservation
-- statement:
--   A single circuit prepares each sampled Hermite function of degree below the cutoff beside its input degree, with the work qubits clean up to the specified Euclidean error. The input degree is preserved exactly, including on the error component of the output. The same circuit, gate bound, and error apply to every individual degree.
-- source:
--   Jain–Iyer–Somma–Bao–Jordan, Efficient Quantum Hermite Transform, arXiv:2510.04929, Lemmas 22 and 26.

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

theorem QuantumLTF.Membership.Supplement.qht_prepare_tagged_basis :
    ∃ Cg Cs : ℝ, 0 < Cg ∧ 0 < Cs ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a → ∃ P : Circuit gates12 (q+(q+a)),
          (P.size : ℝ) ≤ Cs*Real.log ((2:ℝ)^q)^3*Real.log (1/δ) ∧
          ∀ k : Fin D,
            let input := 
              ket (Fin.append (natToBits q k) (fun _ : Fin (q+a) => false))
            let tagged := (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
                (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
                discreteHermiteKet q k (fun j => z (Fin.natAdd q (j.castAdd a))) else 0)
            ‖act P.unitary input - tagged‖ ≤ δ / 2 ∧
            ∀ z : Qubits (q+(q+a)), z ∘ Fin.castAddEmb (q+a) ≠ natToBits q k →
              act P.unitary input z = 0 := by sorry
