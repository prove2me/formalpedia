-- Prove2me | Theorems.hex_b8.hex_ae.Thm_MegaQuOpDecoder_nontrivial_pauli_count
-- name    : MegaQuOpDecoder.nontrivial_pauli_count
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:07.029702+00:00
-- url     : https://prove2.me/theorems/b8ae9e2d-9927-5d4d-b3db-3f5188d06c13
-- title:
--   Count of nontrivial logical Paulis — $4^k-1$; $4^6-1=4095$ for Q70 and $4^2-1=15$ for Q54
-- statement:
--   For every $k\ge0$ there are exactly $4^k-1$ nontrivial $k$-qubit Pauli operators modulo phase, i.e. distinct matrices $P_1\otimes\cdots\otimes P_k$ with $P_i\in\{I,X,Y,Z\}$ other than $I^{\otimes k}$. In particular, for the six logical qubits of a Q70 block there are $4^6-1=4095$, and for the two logical qubits of a Q54 block $4^2-1=15$.
--
--   Differences from the source:
--   - generalization: the two counts $4^6-1=4095$ (Q70) and $4^2-1=15$ (Q54) → additionally the count $4^k-1$ for every $k$; reason: the brief plans the general count; it specializes to both printed instances, which are also stated.
--   - reading: "nontrivial logical Pauli operators" of Q70 (six logical qubits) and Q54 (two logical qubits, PDF 2) → nontrivial phaseless $k$-qubit Pauli tensor products, as a set of matrices, with $k=6$ and $k=2$; reason: logical Paulis of a block with $k$ logical qubits correspond to $k$-qubit Paulis up to phase; the lookup table is indexed by them.
-- source:
--   Ye, Maksymov, Delfosse, arXiv:2608.25027v2, Count of nontrivial logical Paulis (Sec. III B, PDF 5), p. 5

import Mathlib
import Definitions.hex_b0.hex_b9.Def_MegaQuOpDecoder_PauliString

set_option autoImplicit false

namespace MegaQuOpDecoder

/-- Sec. III B, p. 5 — there are `4^k - 1` nontrivial `k`-qubit Pauli operators modulo phase;
for the six logical qubits of a Q70 block this is `4^6 - 1 = 4095`, for the two logical qubits
of a Q54 block `4^2 - 1 = 15`. -/
theorem nontrivial_pauli_count :
    (∀ k : ℕ, (nontrivialPaulis k).ncard = 4 ^ k - 1) ∧
    (nontrivialPaulis 6).ncard = 4095 ∧
    (nontrivialPaulis 2).ncard = 15 := by sorry

end MegaQuOpDecoder
