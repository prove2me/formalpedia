-- Prove2me | Theorems.hex_59.hex_25.Thm_TCS500_Atlas_TCS6448
-- name    : TCS500.Atlas.TCS6448
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:38.812488+00:00
-- url     : https://prove2.me/theorems/59253c05-c3de-5e5f-8d1b-bf695ea8526e
-- title:
--   QMA versus QCMA (TCS-6448)
-- statement:
--   Is $\mathrm{QMA}=\mathrm{QCMA}$ for ordinary promise problems without an oracle? Equivalently, does every promise problem that has a uniform polynomial-time quantum verifier with polynomially many quantum witness qubits also have such a verifier with only polynomially many classical witness bits, with completeness at least $2/3$ and soundness at most $1/3$? The converse inclusion is available by measuring a purported classical witness in the computational basis, so the requested equality is exactly the inclusion $\mathrm{QMA}\subseteq\mathrm{QCMA}$.
--
--   A promise problem is an ordered pair $L=(L_{\mathrm{yes}},L_{\mathrm{no}})$ of disjoint subsets of $\{0,1\}^*$. There is no requirement on inputs outside their union. A verifier is specified by one deterministic classical Turing machine that, on a string $x$ of length $n$, outputs in time polynomial in $n$ the description of a quantum circuit $V_x$, its witness-register lengths and a designated output qubit. All register lengths and the number of gates are bounded by a polynomial depending on the verifier, not on $x$. Apart from its witness registers, the circuit starts with ancillary qubits in state $|0\rangle$. It uses the fixed gate set $\{H,T,\mathrm{CNOT}\}$, acting on specified qubits, where
--
--   $$
--   H=\frac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix},\qquad T=\begin{pmatrix}1&0\\0&e^{i\pi/4}\end{pmatrix},
--   $$
--
--    and $\mathrm{CNOT}|a,b\rangle=|a,a\mathbin\oplus b\rangle$ for bits $a,b$; $\oplus$ is addition modulo two. The circuit accepts when its final computational-basis measurement of the output qubit is 1. Qubits are two-dimensional complex systems; an $m$-qubit pure state is a unit vector in $\mathbb C^{2^m}$, with computational basis $\{|z\rangle:z\in\{0,1\}^m\}$. A mixed state is a positive semidefinite, trace-one complex matrix on this space. For witness density matrix $\rho$, acceptance probability is
--
--   $$
--   \operatorname{Tr}\!\left[\Pi_1V_x\bigl(\rho\otimes |0\rangle\langle0|^{\otimes a}\bigr)V_x^\dagger\right],
--   $$
--
--    where $a$ is the number of ancillary qubits, $V_x^\dagger$ is the conjugate transpose, and $\Pi_1$ projects onto output-qubit value 1 and acts as identity on the other qubits. Positive semidefinite means $v^\dagger\rho v\ge0$ for every vector $v$; $\operatorname{Tr}$ is the sum of diagonal entries. Witnesses may depend arbitrarily on the whole input and need not be efficiently preparable. Circuit uniformity forbids advice depending only on input length, and neither model receives an oracle. The witness is sent once, before verification, with no further interaction. The stated finite universal gate set fixes an encoding; bounded-error classes permit the usual polynomial-overhead approximations of other effective universal gate sets. A different verifier and polynomial bound may be used for each promise problem.
--
--   The class $\mathrm{QMA}$, quantum Merlin–Arthur, consists of the promise problems with such a verifier and one polynomial-length quantum witness register for which both conditions hold: for every $x\in L_{\mathrm{yes}}$, some witness state is accepted with probability at least $2/3$; for every $x\in L_{\mathrm{no}}$, every witness state is accepted with probability at most $1/3$. The quantifiers apply to arbitrary mixed states, not merely the honestly intended state. Pure witnesses suffice for completeness by linearity of acceptance probability.
--
--   The class $\mathrm{QCMA}$, quantum classical Merlin–Arthur, uses the same uniform quantum verifier model, but its witness is a binary string $w\in\{0,1\}^{m(n)}$, loaded in the computational-basis state $|w\rangle$. For every yes-input some such string must be accepted with probability at least $2/3$; for every no-input every such string must be accepted with probability at most $1/3$. Lengths can be padded to a polynomial bound. Classical witnesses are untrusted and may depend on the individual input. They are not trusted advice shared by all inputs of a given length. A QCMA verifier may perform general quantum computation after receiving the classical witness. Equality means equality of the sets of promise problems under these definitions, not equality of the two witness representations for a particular circuit.
--
--   Provide a complete Lean-checked proof of $\mathrm{QMA}\subseteq\mathrm{QCMA}$, or a complete Lean-checked proof of its negation: there exists a disjoint promise pair in QMA for which no uniform polynomial-time QCMA verifier meets both guarantees. The affirmative direction must cover every QMA promise problem, with a possibly different verifier and polynomial witness bound. A negative proof must quantify over all eligible classical-witness verifiers. An oracle separation, a gap between two particular verifiers, or a quantum state's large classical description length does not alone settle the target. The output is a proof of class equality or strict containment, not an approximation to an acceptance probability.
-- source:
--   TCS-6448, QMA versus QCMA, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6448. John Bostanci; Andrew Huang; Vinod Vaikuntanathan Separating Quantum and Classical Advice with Good Codes, TR26-020, first report 10 February 2026; checked revision 1 accepted 12 April 2026. Introduction pp. 1–2 defines QMA/QCMA and records the original question; Theorem 1.1 and Section 6 give the classical-oracle separation. Theorem 1.2 concerns advice, a distinct task. https://eccc.weizmann.ac.il/report/2026/020/. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Quantum.lean (Atlas500.B.tcs6448).

import Definitions.hex_d0.hex_d0.Def_TCS500_B_Quantum

theorem TCS500.Atlas.TCS6448 :
    Atlas500.B.tcs6448 := by sorry
