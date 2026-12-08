-- Prove2me | Theorems.hex_c5.hex_33.Thm_TCS500_Atlas_TCS7169
-- name    : TCS500.Atlas.TCS7169
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:27.20597+00:00
-- url     : https://prove2.me/theorems/c533dc16-8bc2-508a-8b11-04ae26a332c0
-- title:
--   Exact Euclidean SVP in BQP (TCS-7169)
-- statement:
--   Do there exist a uniform quantum algorithm and a polynomial $p$ with the following guarantee? Given an integer matrix $B\in\mathbb Z^{m\times d}$ with $m\ge d\ge1$ and linearly independent columns, the algorithm outputs a nonzero $z\in\mathbb Z^d$ satisfying
--
--   $$
--   \|Bz\|_2=\min_{y\in\mathbb Z^d\setminus\{0\}}\|By\|_2
--   $$
--
--    with probability at least $2/3$. Every execution must take at most $p(N)$ elementary steps, where $N$ is the full binary length of the dimensions and all matrix entries.
--
--   The lattice is $\Lambda(B)=\{Bz:z\in\mathbb Z^d\}$. Its rank is $d$, its ambient dimension is $m$, and its first minimum $\lambda_1(\Lambda(B))$ is the Euclidean norm of a shortest nonzero vector. Full column rank guarantees a positive, attained minimum. The output gives the coefficient vector $z$ in signed binary. Every vector attaining the minimum qualifies, including when there is a tie.
--
--   Use the [uniform quantum circuit model](https://vaclavrozhon.github.io/atlas/definitions.html#quantum). On $1^N$ a classical polynomial-time machine generates a circuit with an $N$-bit input register, zero-initialized ancillas, gates $H,T,\mathrm{CNOT}$ and computational-basis measurement. Classical decoding, circuit size, qubit count, input processing and output writing all have polynomial bounds in $N$. The success guarantee applies separately to each valid basis. Malformed inputs and rank-deficient matrices can be rejected classically. For rational bases, clearing denominators scales all lengths by the same factor and increases the encoding length only polynomially.
--
--   Prove existence of the algorithm with the stated worst-case polynomial cost and exact-search success on every valid basis, or prove that no such algorithm exists. Classical NP-hardness alone does not establish the negative answer for quantum computation. A polynomial-factor approximation, an algorithm for a promised special family, or an exponential-time speedup does not establish the positive answer.
-- source:
--   TCS-7169, Exact Euclidean SVP in BQP, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7169. Daniele Micciancio The Shortest Vector in a Lattice is Hard to Approximate to within Some Constant, Author copy of SIAM J. Comput. 30(6), 2008–2035 (2001); introduction and §3 distinguish exact search, approximate length and the randomized NP-hardness reduction. https://doi.org/10.1137/S0097539700373039. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Lattices.lean (TCS500.Full.D.quantumSVP).

import Definitions.hex_68.hex_d0.Def_TCS500_D_Structures

theorem TCS500.Atlas.TCS7169 :
    TCS500.Full.D.quantumSVP := by sorry
