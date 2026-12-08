-- Prove2me | Theorems.hex_a5.hex_96.Thm_TCS500_Atlas_TCS4894
-- name    : TCS500.Atlas.TCS4894
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:32.040474+00:00
-- url     : https://prove2.me/theorems/a596c254-92dc-5fbe-b107-3b005a7b3d73
-- title:
--   Parity versus \(\mathrm{AC}^{0}\) with shallow quantum preprocessing (TCS-4894)
-- statement:
--   Does every polynomial-size constant-depth classical $\mathrm{AC}^0$ circuit with polynomial-size constant-depth quantum preprocessing have asymptotically zero correlation with parity? Precisely, for every polynomial $p$, constant $d\in\mathbb N$, and sequence $(C_n,f_n)_{n\ge1}$ satisfying the model and bounds below, is
--
--   $$
--   \left|2^{-n}\sum_{x\in\{0,1\}^n}\ \sum_{y\in\{0,1\}^{n+m(n)}}\Pr[C_n(x)=y]f_n(y)(-1)^{\sum_{i=1}^nx_i}\right|\longrightarrow0\quad(n\longrightarrow\infty)?
--   $$
--
--    Here $m(n)\le p(n)$ zero-initialized ancillary qubits are allowed, both circuit stages have depth at most $d$, and both have polynomial size bounded by $p(n)$. There is no geometric locality, uniformity or clean-ancilla condition.
--
--   For $x\in\{0,1\}^n$, parity in the sign convention is $\operatorname{Par}_n(x)=(-1)^{x_1+\cdots+x_n}$. The quantum circuit $C_n$ begins in the computational-basis state $|x\rangle\otimes|0^{m(n)}\rangle$. A qubit is a two-dimensional complex Hilbert space, and the full register has state space $(\mathbb C^2)^{\otimes(n+m(n))}$. A gate is any unitary on one or two qubits, acting as identity on the others. Unitary means $U^\dagger U=UU^\dagger=I$. Gates are arranged in layers, with disjoint supports in each layer. The number of layers is the quantum depth, at most $d$; the total number of nonidentity gates is at most $p(n)$. Any two wires may interact. The ancillary count is separately bounded by $p(n)$, including ancillary wires that are only measured.
--
--   All output wires are measured once in the computational basis. If the product of the layers is $U_n$, the resulting bit string $y$ has probability
--
--   $$
--   \Pr[C_n(x)=y]=|\langle y|U_n|x,0^{m(n)}\rangle|^2.
--   $$
--
--    There are no intermediate measurements, adaptive gate choices or postselection. No ancillary wire has to return to zero, and garbage is allowed. The initial ancillas are zeros, not arbitrary input-dependent advice states. Gates may depend on $n$ and may have arbitrary complex entries satisfying unitarity: this is the source's nonuniform circuit lower-bound model, not a uniform algorithm with free real-number input. Consequently no fixed finite gate alphabet or efficient gate-description requirement is imposed.
--
--   The classical postprocessor $f_n:\{0,1\}^{n+m(n)}\to\{-1,1\}$ is a finite Boolean circuit of unbounded-fan-in AND and OR gates and fan-in-one NOT gates, with constants permitted. Its underlying output bit $b$ is interpreted as $(-1)^b$. Classical depth is the greatest number of gates on an input-to-output path and is at most $d$. Its number of gates is at most $p(n)$; repeated identical incoming wires can be omitted. Including wires in the size instead gives an equivalent polynomial-size family, since the vertex count is polynomial. There are no parity gates, arbitrary Boolean lookup-table gates, threshold gates or extra classical advice inputs. The entire classical circuit is allowed to depend nonuniformly on $n$.
--
--   The two stages are composed once: measure the quantum output, then apply the deterministic classical circuit to that outcome. The correlation is the expectation of $f_n(Y)\operatorname{Par}_n(X)$ when $X$ is uniform on all $n$-bit strings and, conditional on $X=x$, $Y$ follows the Born probabilities above. There is no promise on the input Hamming weight. The average success probability at computing sign parity is $(1+\operatorname{Corr}_n)/2$. Correlation is signed; the displayed limit of its absolute value is equivalent to the source's limit $\operatorname{Corr}_n\to0$. It also rules out a persistent advantage after negating the output.
--
--   The polynomial, depth and circuit sequence are fixed before taking the limit, but are otherwise arbitrary. Equivalently, for each such choice and every real $\varepsilon>0$, there must be an $N$ such that $|\operatorname{Corr}_n|<\varepsilon$ for all $n\ge N$. No particular rate of decay is requested. A refutation can consist of one polynomially bounded sequence and one $\varepsilon>0$ with $|\operatorname{Corr}_n|\ge\varepsilon$ at infinitely many input lengths; constant correlation at every length is sufficient but is not necessary for a negative answer.
--
--   Give a complete Lean-checked proof of the quantified zero-correlation limit, or a complete Lean-checked refutation under the same gate, ancilla, depth, size and average-input conventions. A positive result must allow every polynomially bounded number of zero ancillas and every polynomial-size classical postprocessor. Ancilla-free preprocessing, linear-size classical circuits, geometric restrictions, uniform families, a finite restricted gate set or a worst-case statement about one input do not cover the whole conjecture. A negative result must supply a circuit sequence with a proved failure of convergence; search or sampling advantages for another task do not suffice. This is an exact asymptotic proposition, not a request to estimate a correlation at finitely many sizes.
-- source:
--   TCS-4894, Parity versus \(\mathrm{AC}^{0}\) with shallow quantum preprocessing, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-4894. Slote, Joseph Parity vs. AC0 with Simple Quantum Preprocessing, ITCS2024, pp92:2–92:4: Definition1, Conjecture3 and Theorems4/6; formal Definition12 and Corollaries20–21 also checked. https://doi.org/10.4230/LIPIcs.ITCS.2024.92. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Measurements.lean (Atlas500.B.tcs4894).

import Definitions.hex_a5.hex_52.Def_TCS500_B_Query

theorem TCS500.Atlas.TCS4894 :
    Atlas500.B.tcs4894 := by sorry
