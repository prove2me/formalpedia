-- Prove2me | Theorems.hex_a7.hex_10.Thm_QIPCPQMA_theorem_10_3
-- name    : QIPCPQMA.theorem_10_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:54.726332+00:00
-- url     : https://prove2.me/theorems/a71092b0-67b0-5edc-ae7d-948b3a2eccef
-- title:
--   Theorem 10.3 — $\mathrm{QMA}\subseteq\mathrm{QIPCP}$ with polylog messages, poly communication, polylog queries (corrected: argument order)
-- statement:
--   **Theorem 10.3.** Every promise problem in QMA has a quantum interactive probabilistically checkable proof system (Definitions 4.1-4.2) with
--
--   1. $O(\log^k n)$ messages,
--   2. $O(n^k)$ qubits of communication,
--   3. $O(\log^k n)$ queries,
--
--   which accepts every yes-instance with probability at least $2/3$ for some witness unentangled with the prover's register and some prover, and accepts every no-instance with probability at most $1/3$ for every witness, possibly entangled with the prover's register, and every prover:
--
--   $$\mathrm{QMA}\subseteq\mathrm{QIPCP}\big(\text{messages }O(\mathrm{poly}\log n),\ \text{communication }O(\mathrm{poly}\,n),\ \text{queries }O(\mathrm{poly}\log n)\big).$$
--
--   The verifier holds the quantum witness, sends it to the prover block by block and can never get it back, yet it reads only polylogarithmically many qubits in total. This is a quantum analogue of the PCP theorem in an interactive setting.
--
--   Differences from the source:
--   - correction: QIPCP(O(poly), O(poly log), O(poly log)), read in the order (messages, communication, queries) of Definition 4.3 → O(polylog) messages, O(poly) communication, O(polylog) queries; reason: read literally the theorem claims polylog communication, which this protocol does not have (the witness blocks alone are Θ(n) qubits); the proof counts 2M/m + 2 = polylog(n) messages and poly(n) communication (PDF 46), calls V a poly log-message system (PDF 45), and Theorem 1.1 orders the triple (communication, queries, rounds) (PDF 5)
--   - generalization: completeness c ∈ (0, 1] and soundness s ∈ [0, c) for some constants (Definition 4.2) → completeness 2/3 and soundness 1/3; reason: the Section 4 prose and the end of the proof (PDF 49) give 2/3 and 1/3; explicit thresholds imply the existential form
--   - reading: Definition 4.1's register signature for V_i, with no private verifier register → a private verifier workspace, never sent and not counted as communication or queries, quantum within a round and copied into an untouched record register at the end of every round, so that the memory carried between rounds is classical; V_i acts only on its own outgoing J_i (the decision qubit in the last round), as in Definition 4.1; reason: the protocol keeps private coins across rounds (s_c, s'_g and the sampled term, Definition 10.2), Section 1.4 calls it private-coin, and the Section 1.1 model (PDF 4-5), which Section 4 calls equivalent, gives the verifier private classical registers
--   - encoding: a prover register P of arbitrary dimension; prover strategies are quantum channels P_i → every finite dimension d of P; each P_i as a unitary on P, the witness blocks and message copies received so far, and the fresh register R_i; reason: Stinespring dilation onto a larger finite register (whose ancilla starts in |0⟩) represents every channel, and blocks once sent are never returned
--   - encoding: V_i a polynomial-time quantum algorithm taking x as input; classical messages J_i → V_i a circuit over the universal gate set {H, Λ(P)}, all circuits produced from x by one polynomial-time machine (register sizes in unary); measurements deferred; J_i sent as a computational-basis copy; reason: the gate set of the published QMA definition; uniform generation bounds every size by a polynomial; copying makes the message classical
--   - encoding: the first bit of J_{h+1} is the decision → a single decision qubit, acted on only by the last circuit V_{h+1}; reason: the other bits of J_{h+1} are never sent and can be kept in the private register
--   - encoding: O(poly), O(poly log); QMA ⊆ QIPCP(…) → for every L ∈ QMA there are c, k ∈ ℕ and resource functions with messages(n) ≤ c·log₂(n+2)^k, communication(n) ≤ c·(n+2)^k, queries(n) ≤ c·log₂(n+2)^k and L ∈ QIPCP with these functions; reason: a class with O(·) arguments is the union over functions in those classes
--   - encoding: q_i is the number of qubits accessed by V_i in (R_1, …, R_{i−1}, W_i, …, W_h) → the number of such wires targeted by some gate of V_i's circuit; reason: a qubit is accessed exactly when a gate acts on it
--   - reading: completeness max_ψ ω(V, |ψ⟩_W|0⟩_P) ≥ c → some witness ψ and some prover strategy are accepted with probability ≥ c; reason: Definition 4.2 glosses it as 'there exists a quantum witness and an honest prover strategy under which the verifier accepts with probability at least c'
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, p. 42, PDF 45, Theorem 10.3

import Definitions.hex_0e.hex_d0.Def_QIPCPQMA_Model

namespace QIPCPQMA

/-- arXiv:2606.09588v1, Theorem 10.3 (p. 42, PDF 45), with the argument order corrected:
`QMA ⊆ QIPCP(messages O(polylog), communication O(poly), queries O(polylog))`. Every promise
problem in QMA has a uniformly generated qIPCP system with `O(log^k n)` messages, `O(n^k)` qubits
of communication and `O(log^k n)` queries that accepts every yes-instance with probability at
least `2/3` (some witness, prover register in `|0⟩`, some prover) and every no-instance with
probability at most `1/3` (every finite-dimensional prover register, every possibly entangled
witness state, every prover). -/
theorem theorem_10_3 :
    ∀ L ∈ QMAPerfectCompleteness.Main.QMA, ∃ (c k : ℕ) (msgs comm qry : ℕ → ℕ),
      (∀ n, (msgs n : ℝ) ≤ c * Real.logb 2 (n + 2) ^ k) ∧
      (∀ n, comm n ≤ c * (n + 2) ^ k) ∧
      (∀ n, (qry n : ℝ) ≤ c * Real.logb 2 (n + 2) ^ k) ∧
      L ∈ QIPCPWith (2 / 3) (1 / 3) msgs comm qry := by sorry

end QIPCPQMA
