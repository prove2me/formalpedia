-- Prove2me | Theorems.hex_56.hex_c3.Thm_EisertEntQIT_NonlocalGates_proposition_4_1
-- name    : EisertEntQIT.NonlocalGates.proposition_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:09:18.80757+00:00
-- url     : https://prove2.me/theorems/56c370ca-7218-5101-98c6-f5af61b1771a
-- title:
--   Proposition 4.1 — one shared ebit and one bit in each direction are necessary and sufficient for a non-local CNOT
-- statement:
--   Let Alice (party 0) hold the control qubit and Bob (party 1) the target qubit of a quantum CNOT gate. Then:
--
--   1. (sufficiency) there is an LOCC protocol that implements the CNOT in the sense of Eq. (4.1) from one ebit shared by Alice and Bob and sends exactly one bit from Alice to Bob and one bit from Bob to Alice;
--   2. (necessity of communication) every LOCC protocol that implements the CNOT, from any initial state $\omega$ of the auxiliary systems, sends at least one bit from Alice to Bob and at least one bit from Bob to Alice;
--   3. (necessity of entanglement) every LOCC protocol that implements the CNOT from $e$ shared ebits has $e\ge1$.
--
--   Differences from the source:
--   - reading: "a single shared ebit and one bit of classical communication in each direction", resources of a non-local implementation (Eq. (4.1)) not formally defined → protocols = finite sequences of local trace-preserving operations and one-bit messages (`Protocol`), bits counted per direction (`bitsFromTo`), ebits = an initial auxiliary state that is a product of e maximally entangled pairs with work qubits in |0⟩ (`ebitState`); reason: the thesis counts exactly these resources (pp. 77, 80) and reads "e ebits" as a product of e maximally entangled pairs (p. 83); every finite-round LOCC protocol with bit messages has this form
--   - reading: "necessary" → the communication lower bound holds for every protocol implementing the CNOT from any initial auxiliary state ω; the entanglement lower bound is e ≥ 1 for every protocol implementing it from e shared ebits; reason: Eq. (4.1) allows any ω, and the thesis measures entanglement in ebits
--   - generalization: ebits shared by two parties → the necessity clause also covers pairings in which both halves of an ebit belong to the same party; reason: every pairing of two different parties is an instance, and a locally held pair only adds protocols
--   - encoding: "using" one ebit and one bit each way → exactly one ebit (`Fin 1`) and exactly one bit each way; reason: a protocol with fewer messages can be padded with messages that are ignored, so "at most" and "exactly" are equivalent
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 4.1, p. 80

import Mathlib
import Definitions.hex_05.hex_f5.Def_EisertEntQIT_NonlocalGates_controlledGate
import Definitions.hex_5e.hex_99.Def_EisertEntQIT_NonlocalGates_Protocol
import Definitions.hex_f1.hex_7e.Def_EisertEntQIT_NonlocalGates_Implements

open Matrix
open scoped ComplexOrder

namespace EisertEntQIT.NonlocalGates

/-- Proposition 4.1 (p. 80), Eisert, arXiv:quant-ph/0610253v1: a single shared ebit and one bit
of classical communication in each direction are necessary and sufficient for the non-local
implementation of a quantum CNOT gate (Alice, party `0`, holds the control qubit; Bob, party `1`,
the target qubit).

* Sufficiency: some protocol with one shared ebit implements the CNOT (Eq. (4.1)) and sends
  exactly one bit from Alice to Bob and one bit from Bob to Alice.
* Necessity of the communication: every protocol implementing the CNOT, from any initial
  auxiliary state `ω`, sends at least one bit in each direction.
* Necessity of the entanglement: every protocol implementing the CNOT from `e` shared ebits has
  `e ≥ 1`. -/
theorem proposition_4_1 :
    (∃ (m : ℕ) (pr : Fin 1 → Fin 2 × Fin 2) (P : Protocol (Fin 2) (Fin 2 × EbitAnc 1 m)),
      (∀ k, (pr k).1 ≠ (pr k).2) ∧ Implements cnot (ebitState pr m) P ∧
        bitsFromTo P 0 1 = 1 ∧ bitsFromTo P 1 0 = 1) ∧
    (∀ (A : Type) [Fintype A] [DecidableEq A] (ω : Matrix (Fin 2 → A) (Fin 2 → A) ℂ)
        (P : Protocol (Fin 2) (Fin 2 × A)),
      IsDensity ω → Implements cnot ω P → 1 ≤ bitsFromTo P 0 1 ∧ 1 ≤ bitsFromTo P 1 0) ∧
    (∀ (e m : ℕ) (pr : Fin e → Fin 2 × Fin 2) (P : Protocol (Fin 2) (Fin 2 × EbitAnc e m)),
      Implements cnot (ebitState pr m) P → 1 ≤ e) := by sorry

end EisertEntQIT.NonlocalGates
