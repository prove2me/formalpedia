-- Prove2me | Theorems.hex_71.hex_97.Thm_TCS500_Atlas_TCS0027
-- name    : TCS500.Atlas.TCS0027
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:25.621477+00:00
-- url     : https://prove2.me/theorems/71979fb9-46b0-5f77-b610-5d162c347de8
-- title:
--   Black-box unitary synthesis (TCS-0027)
-- statement:
--   Is there one polynomial-time uniform family of polynomial-size quantum oracle circuits $\{A_n\}_{n\ge1}$ such that, for every $n$-qubit unitary matrix $U$, some Boolean function $f_U:\{0,1\}^{m(n)}\to\{0,1\}$ makes the channel implemented by $A_n^{f_U}$ approximate $\rho\mapsto U\rho U^\dagger$ within diamond distance $1/10$? The oracle input length $m(n)$, total number of qubits, number of ordinary gates, and number of oracle calls must all be bounded by one fixed polynomial in $n$. The circuit family is chosen before $U$; only the Boolean oracle may depend on $U$. This is the fixed-constant-error version of black-box unitary synthesis.
--
--   An $n$-qubit system has state space $\mathbb C^{2^n}$. A unitary matrix satisfies $U^\dagger U=UU^\dagger=I$, where $\dagger$ denotes conjugate transpose. A density matrix is a positive semidefinite matrix with trace one and describes a possibly mixed quantum state.
--
--   Each circuit receives an arbitrary $n$-qubit input, initializes all additional qubits to zero, and outputs a specified $n$-qubit register. Other registers are discarded, inducing a quantum channel $\Phi_{A_n^{f_U}}$. The ordinary gate set is Hadamard $H=2^{-1/2}\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$, the phase gate $T=\operatorname{diag}(1,e^{i\pi/4})$, its inverse, and controlled NOT. Gates may act on any named wires. One oracle call applies $|z,b\rangle\mapsto|z,b\mathbin{\oplus}f_U(z)\rangle$ to the address and answer registers, including on superpositions; $\oplus$ is addition modulo two. All calls use the same fixed Boolean function. Oracle inputs and answer registers count toward the qubit bound. The oracle's own computation is uncharged, but every ordinary gate and each oracle call counts toward circuit size. General adaptive quantum computation is allowed through its equivalent coherent circuit representation with polynomially many ancillas.
--
--   Uniformity means that a single deterministic Turing machine, on input $1^n$, outputs the complete gate and wire list in time polynomial in $n$. It receives no description of $U$. The oracle function may be arbitrary, and no efficient procedure for computing it or deriving it from $U$ is required. No additional quantum advice, input-dependent initial ancilla, postselection, or other oracle is available.
--
--   For channels with $n$-qubit input and output, define their diamond distance by
--
--   $$
--   D_\diamond(\Phi,\Psi)=\tfrac12\sup_{\rho}\|((\Phi-\Psi)\otimes\operatorname{id}_R)(\rho)\|_1,
--   $$
--
--    where $R$ is an untouched $n$-qubit reference register and the supremum ranges over density matrices on input and reference together. The trace norm is $\|M\|_1=\operatorname{Tr}\sqrt{M^\dagger M}$. The desired inequality holds for every input, including one entangled with the reference. The constant $1/10$ is the allowed channel-approximation error, not an acceptance-probability or heralded-success condition. Global phases of $U$ are irrelevant to its channel.
--
--   Give a complete mathematically correct Lean-checked proof that such a universal efficient oracle-circuit family exists, or a proof of its negation. A positive proof must supply the uniform circuit family and show the existence of a suitable Boolean oracle for every unitary while meeting all resource and diamond-distance bounds. A negative proof must rule out polynomially many sequential oracle calls with polynomial total computation. A lower bound restricted to one query, parallel queries, or a prescribed oracle encoding does not suffice.
-- source:
--   TCS-0027, Black-box unitary synthesis, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0027. Scott Aaronson Open Problems Related to Quantum Query Complexity, Section 6, Problem 6; distinguishes preparing a state from implementing a unitary on arbitrary inputs. https://www.scottaaronson.com/papers/open.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Query.lean (Atlas500.B.tcs0027).

import Definitions.hex_a5.hex_52.Def_TCS500_B_Query

theorem TCS500.Atlas.TCS0027 :
    Atlas500.B.tcs0027 := by sorry
