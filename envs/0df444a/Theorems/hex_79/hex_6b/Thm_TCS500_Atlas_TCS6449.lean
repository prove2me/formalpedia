-- Prove2me | Theorems.hex_79.hex_6b.Thm_TCS500_Atlas_TCS6449
-- name    : TCS500.Atlas.TCS6449
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:40.163072+00:00
-- url     : https://prove2.me/theorems/796b5acc-b52f-54a2-833e-38c6c423e115
-- title:
--   Quantum versus classical nonuniform advice (TCS-6449)
-- statement:
--   Is $\mathrm{BQP/qpoly}=\mathrm{BQP/poly}$ as classes of languages without an oracle? Explicitly, for every language decidable by a uniform polynomial-time quantum algorithm supplied with a polynomial-size quantum advice state depending only on input length, does some uniform polynomial-time quantum algorithm with polynomial-length classical advice decide the same language with error at most $1/3$ on every input? The algorithm and polynomial advice bound may change. The reverse inclusion follows by encoding a classical advice string in the computational basis.
--
--   A language is a set $L\subseteq\{0,1\}^*$; here every binary string must be decided, with no promise excluding some inputs. For each $n\ge0$, let $m(n),a(n)$ be nonnegative integers bounded by a fixed polynomial. A single deterministic classical Turing machine, given an input string $x$ of length $n$, generates in polynomial time a quantum circuit $U_x$ with an $m(n)$-qubit advice register, $a(n)$ ancillary qubits initialized to $|0\rangle$, polynomially many gates, and one designated output qubit. The generating machine has no advice and no oracle. It uses the fixed exact gates $H,T,\mathrm{CNOT}$, with
--
--   $$
--   H=\frac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix},\qquad T=\begin{pmatrix}1&0\\0&e^{i\pi/4}\end{pmatrix},\qquad \mathrm{CNOT}|b,c\rangle=|b,b\mathbin\oplus c\rangle,
--   $$
--
--    where $b,c\in\{0,1\}$ and $\oplus$ is addition modulo two. The circuit outputs the computational-basis measurement of its output qubit. The quantum advice family is a sequence $(\rho_n)_{n\ge0}$ of density matrices on $\mathbb C^{2^{m(n)}}$. A density matrix is positive semidefinite with trace one; positive semidefinite means $v^\dagger\rho_nv\ge0$ for all vectors $v$, and trace is the sum of diagonal entries. The probability of output 1 is
--
--   $$
--   \operatorname{Tr}\!\left[\Pi_1U_x\bigl(\rho_n\otimes|0\rangle\langle0|^{\otimes a(n)}\bigr)U_x^\dagger\right],
--   $$
--
--    where $\Pi_1$ projects onto output 1 and is identity on the remaining qubits, and dagger denotes conjugate transpose. The language belongs to $\mathrm{BQP/qpoly}$ if some such generating machine, polynomial bounds and advice family satisfy output-1 probability at least $2/3$ for every $x\in L$ and at most $1/3$ for every $x\notin L$. The same fixed $\rho_n$ must work for all $2^n$ strings of length $n$. A fresh copy of that state is supplied for each independent computation; no cloning or repeated reuse of a consumed copy is promised. Advice is trusted: the requirement concerns the selected family, not all possible advice states. There is no computability or efficient-preparation requirement on the family, and its preparation cost is not charged. The language belongs to $\mathrm{BQP/poly}$ if the advice can instead be a binary string $b_n\in\{0,1\}^{m(n)}$, supplied as the basis state $|b_n\rangle$. Its length may have a different polynomial bound and the circuit may be different, but $b_n$ still depends only on $n$, need not be computable, and must work for every length-$n$ input. Both classes use uniform quantum computation in addition to the explicitly allowed nonuniform advice. BQP abbreviates bounded-error quantum polynomial time; poly and qpoly indicate classical-bit and quantum-qubit advice of polynomial length.
--
--   Give a complete Lean-checked proof of $\mathrm{BQP/qpoly}\subseteq\mathrm{BQP/poly}$, or a complete Lean-checked proof that some language has quantum advice as defined but no eligible classical-advice algorithm and family. An affirmative proof need not produce the classical advice efficiently, but must establish one length-indexed family and a uniform algorithm that work for all inputs. A negative proof must rule out every polynomial advice length, every classical advice family and every uniform quantum algorithm. A separation of promise problems alone does not automatically meet this card’s retained total-language target. Oracle separations, a difficult-to-describe state, or an advantage for advice selected after seeing the input do not suffice.
-- source:
--   TCS-6449, Quantum versus classical nonuniform advice, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6449. John Bostanci; Andrew Huang; Vinod Vaikuntanathan Separating Quantum and Classical Advice with Good Codes, ECCC TR26-020, revision 1, 12 April 2026; Introduction definitions on p. 1, Theorem 1.2 and Section 7. Quantum versus classical advice with quantum access to a standard classical oracle; ordinary classes remain distinct from this theorem. https://eccc.weizmann.ac.il/report/2026/020/. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Quantum.lean (Atlas500.B.tcs6449).

import Definitions.hex_d0.hex_d0.Def_TCS500_B_Quantum

theorem TCS500.Atlas.TCS6449 :
    Atlas500.B.tcs6449 := by sorry
