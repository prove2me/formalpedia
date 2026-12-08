-- Prove2me | Theorems.hex_78.hex_72.Thm_TriangleMagic_corollary_1
-- name    : TriangleMagic.corollary_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:35:36.999172+00:00
-- url     : https://prove2.me/theorems/78720f03-e9bc-59f1-b40a-3d055d9bb4b7
-- title:
--   Corollary 1: one use of a channel yields single-qubit magic by stabilizer operations iff its Choi state is Triangle-detected
-- statement:
--   **Corollary 1.** Let $n,m\ge1$ and let $\mathcal C$ be a quantum channel from $n$ to $m$ qubits. Then $\mathcal C$ can be used to non-deterministically produce a single-qubit magic state by stabilizer operations — a stabilizer input state on $n+k$ qubits, one application of $\mathcal C$ to its first $n$ qubits, then Clifford unitaries, Pauli measurements with post-selection, stabilizer ancillas and discarding — if and only if its Choi state $(I_n\otimes\mathcal C)(\Phi_n^+)$, $|\Phi^+_n\rangle=2^{-n/2}\sum_{i=0}^{2^n-1}|ii\rangle$, is detected by the $(n+m)$-qubit Triangle Criterion.
--
--   Differences from the source:
--   - reading: "it can be used to non-deterministically produce a single-qubit magic state by stabilizer operations, including stabilizer-state inputs" → one use of $\mathcal C$ on the first $n$ qubits of a stabilizer input $\sigma\in\mathrm{STAB}_{n+k}$ (any $k$), followed by a protocol of Theorem 2 with a magic single-qubit output; reason: the proof prepares the Choi state with one query and simulates one use by Bell-measurement post-selection (B3); several uses would be a different claim (Theorem 3 shows copies matter); stabilizer operations before the channel turn a stabilizer input into a scaled stabilizer state, so they are covered by $\sigma$
--   - encoding: a quantum channel $\mathcal C:\mathcal H_{2^n}\to\mathcal H_{2^m}$ → a map in Kraus form $\mathcal C(X)=\sum_iK_iXK_i^\dagger$, $\sum_iK_i^\dagger K_i=I$; reason: in finite dimension this is equivalent to completely positive and trace preserving
--   - encoding: $I_n\otimes\mathcal C(\Phi^+_n)$ → an $(n+m)$-qubit operator, reference on the first $n$ qubits, channel output on the last $m$; reason: the paper's ordering $|ii\rangle$ with the channel on the second factor
--   - encoding: the traces $\mathrm{Tr}(AB)$ of products of Hermitian operators ($\mathrm{Tr}(\rho\psi)$, $\mathrm{Tr}(\psi_i\psi_j)$, $\mathrm{Tr}\rho^2$, $\mathrm{Tr}(W\rho)$) → their real parts `ovl A B = Re Tr(A B)` (`purity ρ = ovl ρ ρ`); reason: these traces are real, so taking the real part changes no instance
--   - reading: a channel $\mathcal C:\mathcal H_{2^n}\to\mathcal H_{2^m}$ between qubit systems → $n\ge1$ and $m\ge1$; reason: the paper's standing convention for $n$-qubit systems (p. 2); a zero-qubit input or output is a state preparation or a trace, not a channel between qubit registers
-- source:
--   Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777v2, Corollary 1, p. 3

import Mathlib
import Definitions.hex_8e.hex_8b.Def_TriangleMagic_TriangleCriterion
import Definitions.hex_2a.hex_e8.Def_TriangleMagic_Channel

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Corollary 1** (arXiv:2512.16777v2, p. 3). A quantum channel `C` from `n` to `m` qubits can be
used (once) to non-deterministically produce a single-qubit magic state by stabilizer operations
(stabilizer-state inputs, Clifford unitaries, Pauli measurements with post-selection) if and only
if its Choi state `(I_n ⊗ C)(Φ⁺_n)` is detected by the `(n + m)`-qubit Triangle Criterion. -/
theorem corollary_1 {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (C : Mat n → Mat m)
    (hC : IsChannel C) :
    ChannelConvertible C ↔ TriangleDetected (choiState C) := by sorry

end TriangleMagic
