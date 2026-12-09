-- Prove2me | Theorems.hex_90.hex_00.Thm_QuantumLTF_Membership_Supplement_retained_register_spectator_injection
-- name    : QuantumLTF.Membership.Supplement.retained_register_spectator_injection
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T11:31:03.104988+00:00
-- url     : https://prove2.me/theorems/9000a29e-7f2a-5cd5-b51e-2ad4efca9c1f
-- title:
--   Injective spectator labels from retained decoder and dormant registers
-- statement:
--   A retained reversible decoder output together with the untouched dormant wires determines the original transcript uniquely from the spectator coordinates.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
open QAlgorithms

open Classical in
theorem QuantumLTF.Membership.Supplement.retained_register_spectator_injection {T : Type*} {m p d o : ℕ}
    (post : Fin p ↪ Fin m) (inactive : Fin d ↪ Fin m) (place : Fin o ↪ Fin m)
    (hpost : ∀ i, post i ∉ Set.range place) (hinactive : ∀ i, inactive i ∉ Set.range place)
    (input : T ↪ Qubits p) (decode : Equiv.Perm (Qubits p))
    (out : T → Qubits d → Qubits m)
    (hP : ∀ t z, out t z ∘ post = decode (input t))
    (hD : ∀ t z, out t z ∘ inactive = z) :
    ∃ embed : T × Qubits d ↪ ({i : Fin m // i ∉ Set.range place} → Bool),
      ∀ t z i, embed (t,z) i = out t z i.1 := by sorry
