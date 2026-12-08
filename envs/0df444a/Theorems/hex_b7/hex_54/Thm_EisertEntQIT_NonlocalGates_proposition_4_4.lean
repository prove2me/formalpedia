-- Prove2me | Theorems.hex_b7.hex_54.Thm_EisertEntQIT_NonlocalGates_proposition_4_4
-- name    : EisertEntQIT.NonlocalGates.proposition_4_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:09:19.784324+00:00
-- url     : https://prove2.me/theorems/b7540668-27dd-501e-a896-66a5f59ded59
-- title:
--   Proposition 4.4 — two shared ebits and four bits suffice for a non-local three-party control-U gate
-- statement:
--   Let $U$ be a unitary $2\times2$ matrix, and let parties 0 and 1 hold the control qubits and party 2 the target qubit of the three-party control-$U$ gate $\Lambda_3(U)$. Then there is an LOCC protocol that implements $\Lambda_3(U)$ in the sense of Eq. (4.1) from two shared ebits, each shared by two different parties, and sends four bits of classical communication in total.
--
--   Differences from the source:
--   - reading: resources of a non-local implementation (Eq. (4.1)) not formally defined → protocols = finite sequences of local trace-preserving operations and one-bit messages (`Protocol`), classical communication counted in total (`totalBits`), ebits = an initial auxiliary state that is a product of e maximally entangled pairs with work qubits in |0⟩ (`ebitState`); reason: the thesis counts these resources (pp. 77, 83) and reads "two ebits" as a product of two maximally entangled pairs (p. 83); every finite-round LOCC protocol with bit messages has this form
--   - reading: Λ(U) of Eq. (4.6), whose action u_{y0}|…,0⟩ + u_{y1}|…,1⟩ is the transpose of the block U of the matrix form (4.7) → the matrix form (4.7), block U; reason: (4.6) and (4.7) disagree by a transpose in the stated lexicographic basis; U^T is unitary whenever U is, so the statement for every unitary U is the same under either reading
--   - encoding: "two shared ebits and four bits … are sufficient" → exactly two ebits (`Fin 2`) and exactly four bits; reason: a protocol with fewer messages can be padded with messages that are ignored, so "at most" and "exactly" are equivalent
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 4.4, p. 83

import Mathlib
import Definitions.hex_05.hex_f5.Def_EisertEntQIT_NonlocalGates_controlledGate
import Definitions.hex_5e.hex_99.Def_EisertEntQIT_NonlocalGates_Protocol
import Definitions.hex_f1.hex_7e.Def_EisertEntQIT_NonlocalGates_Implements

open Matrix
open scoped ComplexOrder

namespace EisertEntQIT.NonlocalGates

/-- Proposition 4.4 (p. 83), Eisert, arXiv:quant-ph/0610253v1: two shared ebits and four bits of
classical communication are sufficient for the local implementation of a non-local control-`U`
gate of three parties: for every unitary `2 × 2` matrix `U`, the gate `Λ₃(U)` (control qubits at
parties `0` and `1`, target at party `2`) is implemented (Eq. (4.1)) by some protocol with two
shared ebits, each between two different parties, that sends four bits of classical
communication. -/
theorem proposition_4_4 (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ (m : ℕ) (pr : Fin 2 → Fin 3 × Fin 3) (P : Protocol (Fin 3) (Fin 2 × EbitAnc 2 m)),
      (∀ k, (pr k).1 ≠ (pr k).2) ∧
        Implements (controlledGate (2 : Fin 3) U) (ebitState pr m) P ∧ totalBits P = 4 := by sorry

end EisertEntQIT.NonlocalGates
