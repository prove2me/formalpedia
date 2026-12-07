-- Prove2me | Theorems.hex_84.hex_1d.Thm_QuantumLTF_Membership_Supplement_qht_clock_register_embedding
-- name    : QuantumLTF.Membership.Supplement.qht_clock_register_embedding
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T21:32:41.47836+00:00
-- url     : https://prove2.me/theorems/841d362f-fc36-5bc8-aff1-07314a1db67e
-- title:
--   Embed a circuit on the middle Hermite clock register
-- statement:
--   A circuit on the middle clock register can be applied while leaving both the sample and work registers untouched, with the original gate count. On each product input the output amplitudes factor into the spectator amplitudes and the transformed clock amplitudes.
-- source:
--   Exact phase-estimation circuit for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
open QAlgorithms QuantumLTF.Membership Thm49Primitives
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem QuantumLTF.Membership.Supplement.qht_clock_register_embedding (q a : ℕ) (D : Circuit gates12 q) :
    ∃ C : Circuit gates12 (q+(q+a)), C.size = D.size ∧
      ∀ (ψ : Qubits q → Qubits a → ℂ) (v : EuclideanSpace ℂ (Qubits q))
        (x u : Qubits q) (w : Qubits a),
        act C.unitary (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
          ψ (z ∘ Fin.castAddEmb (q+a)) (fun j => z (Fin.natAdd q (Fin.natAdd q j))) *
            v (fun j => z (Fin.natAdd q (j.castAdd a))))
          (Fin.append x (Fin.append u w)) =
        ψ x w * act D.unitary v u := by sorry
