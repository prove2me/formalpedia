-- Prove2me | Theorems.hex_97.hex_fd.Thm_QuantumLTF_Membership_Supplement_qht_tag_degree_basis
-- name    : QuantumLTF.Membership.Supplement.qht_tag_degree_basis
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-05T21:22:21.726917+00:00
-- url     : https://prove2.me/theorems/97fd3fda-e5ea-5790-bde4-d8fe46232072
-- title:
--   Forward grid Hermite phase estimation on individual degree states
-- statement:
--   A single circuit acts on each sampled Hermite function of degree below the cutoff by writing its degree in a dedicated register, with the other work wires clean up to Euclidean error. The per-degree tolerance is tightened by the square root of the band dimension so that arbitrary coherent superpositions follow by a linear error estimate. The grid and gate bounds match the clean forward tagger.
-- source:
--   Jain–Iyer–Somma–Bao–Jordan, Efficient Quantum Hermite Transform, arXiv:2510.04929, Theorem 5 and Lemma 27.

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

theorem QuantumLTF.Membership.Supplement.qht_tag_degree_basis :
    ∃ Cg Cs : ℝ, 0 < Cg ∧ 0 < Cs ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a → ∃ W : Circuit gates12 (q+(q+a)),
          (W.size : ℝ) ≤ Cs*Real.log ((2:ℝ)^q)^3*Real.log (1/δ) ∧
          ∀ k : Fin D,
            let tagged := (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
                (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
                discreteHermiteKet q k (fun j => z (Fin.natAdd q (j.castAdd a))) else 0)
            let erased := (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if ∀ j : Fin (q+a), z (Fin.natAdd q j) = false then
                discreteHermiteKet q k (z ∘ Fin.castAddEmb (q+a)) else 0)
            ‖act W.unitary erased - tagged‖ ≤ δ / (2 * Real.sqrt D) := by sorry
