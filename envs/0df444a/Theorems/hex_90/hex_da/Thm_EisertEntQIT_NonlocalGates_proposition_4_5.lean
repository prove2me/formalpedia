-- Prove2me | Theorems.hex_90.hex_da.Thm_EisertEntQIT_NonlocalGates_proposition_4_5
-- name    : EisertEntQIT.NonlocalGates.proposition_4_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:09:18.871086+00:00
-- url     : https://prove2.me/theorems/90dac1da-60fa-5f3b-b9a4-a59eee57e25e
-- title:
--   Proposition 4.5 — an N-party control-U gate (N ≥ 3) is implementable non-locally with N − 1 shared ebits and 2(N − 1) bits
-- statement:
--   Let $N\ge3$, let $U$ be a unitary $2\times2$ matrix, and let parties $0,\dots,N-2$ hold the $N-1$ control qubits and party $N-1$ the target qubit of the $N$-party control-$U$ gate $\Lambda_N(U)$. Then there is an LOCC protocol that implements $\Lambda_N(U)$ in the sense of Eq. (4.1) from $N-1$ shared ebits, each shared by two different parties, and sends $2(N-1)$ bits of classical communication in total.
--
--   Differences from the source:
--   - reading: resources of a non-local implementation (Eq. (4.1)) not formally defined → protocols = finite sequences of local trace-preserving operations and one-bit messages (`Protocol`), classical communication counted in total (`totalBits`), ebits = an initial auxiliary state that is a product of e maximally entangled pairs with work qubits in |0⟩ (`ebitState`); reason: the thesis counts these resources (pp. 77, 84) and reads "e ebits" as a product of e maximally entangled pairs (p. 83); every finite-round LOCC protocol with bit messages has this form
--   - reading: Λ_N(U) of Eq. (4.6), whose action u_{y0}|…,0⟩ + u_{y1}|…,1⟩ is the transpose of the block U of the matrix form (4.7) → the matrix form (4.7), block U; reason: (4.6) and (4.7) disagree by a transpose in the stated lexicographic basis; U^T is unitary whenever U is, so the statement for every unitary U is the same under either reading
--   - encoding: "using 2(N − 1) bits … and N − 1 shared ebits" → exactly N − 1 ebits (`Fin (N - 1)`) and exactly 2(N − 1) bits; reason: a protocol with fewer messages can be padded with messages that are ignored, so "at most" and "exactly" are equivalent
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 4.5, p. 84

import Mathlib
import Definitions.hex_05.hex_f5.Def_EisertEntQIT_NonlocalGates_controlledGate
import Definitions.hex_5e.hex_99.Def_EisertEntQIT_NonlocalGates_Protocol
import Definitions.hex_f1.hex_7e.Def_EisertEntQIT_NonlocalGates_Implements

open Matrix
open scoped ComplexOrder

namespace EisertEntQIT.NonlocalGates

/-- Proposition 4.5 (p. 84), Eisert, arXiv:quant-ph/0610253v1: an `N` party control-`U` gate with
`N ≥ 3` can be implemented using `2(N − 1)` bits of classical communication and `N − 1` shared
ebits. Parties `0, …, N − 2` hold the control qubits and party `N − 1` the target qubit; for every
unitary `2 × 2` matrix `U`, the gate `Λ_N(U)` is implemented (Eq. (4.1)) by some protocol with
`N − 1` shared ebits, each between two different parties, that sends `2(N − 1)` bits of classical
communication. -/
theorem proposition_4_5 (N : ℕ) (hN : 3 ≤ N) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ (m : ℕ) (pr : Fin (N - 1) → Fin N × Fin N)
      (P : Protocol (Fin N) (Fin 2 × EbitAnc (N - 1) m)),
      (∀ k, (pr k).1 ≠ (pr k).2) ∧
        Implements (controlledGate (⟨N - 1, by omega⟩ : Fin N) U) (ebitState pr m) P ∧
        totalBits P = 2 * (N - 1) := by sorry

end EisertEntQIT.NonlocalGates
