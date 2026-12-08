-- Prove2me | Theorems.hex_6e.hex_31.Thm_TCS500_Atlas_TCS6518
-- name    : TCS500.Atlas.TCS6518
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:39.763486+00:00
-- url     : https://prove2.me/theorems/6e316183-ee93-58bf-9aed-6750850c4f0b
-- title:
--   NPT bound entanglement (TCS-6518)
-- statement:
--   Does there exist a negative-partial-transpose state that is undistillable for every finite number of copies? Precisely, are there integers $a,b\ge2$ and a density matrix $\rho$ on $\mathbb C^a\otimes\mathbb C^b$ such that $\rho^{\Gamma_B}$ has a strictly negative eigenvalue and
--
--   $$
--   \langle\psi,(\rho^{\Gamma_B})^{\otimes k}\psi\rangle\ge0
--   $$
--
--    for every integer $k\ge1$ and every unit vector $\psi\in(\mathbb C^a)^{\otimes k}\otimes(\mathbb C^b)^{\otimes k}$ of Schmidt rank at most two across the displayed bipartition? The same dimensions and the same state must satisfy the condition for all $k$.
--
--   All vector spaces are finite-dimensional over $\mathbb C$. The inner product is $\langle u,v\rangle=\sum_j\overline{u_j}v_j$, and a unit vector has $\langle u,u\rangle=1$. A density matrix $\rho$ is Hermitian, positive semidefinite and of trace one: $\rho=\rho^\dagger$, $\langle v,\rho v\rangle\ge0$ for every vector $v$, and the sum of its diagonal entries is one. Dagger denotes conjugate transpose. In the fixed standard product basis, with indices $i,r\in\{1,\ldots,a\}$ and $j,s\in\{1,\ldots,b\}$, its partial transpose on the second party is
--
--   $$
--   (\rho^{\Gamma_B})_{(i,j),(r,s)}=\rho_{(i,s),(r,j)}.
--   $$
--
--    This matrix is Hermitian but need not be positive semidefinite. Negative partial transpose, abbreviated NPT, means it has an eigenvalue strictly less than zero. Positive partial transpose, abbreviated PPT, means all its eigenvalues are nonnegative; zero eigenvalues do not make a state NPT. The $k$-fold tensor power is the Kronecker product of $k$ copies of the same matrix. When evaluating the displayed expectation, regroup the tensor factors from $(A_1B_1)\cdots(A_kB_k)$ into $(A_1\cdots A_k)(B_1\cdots B_k)$, where $A_j=\mathbb C^a$ and $B_j=\mathbb C^b$. The corresponding permutation of basis vectors is part of this identification. Schmidt rank of $\psi$ across these two groups is the least integer $r$ such that $\psi=\sum_{j=1}^r u_j\otimes v_j$, with $u_j\in(\mathbb C^a)^{\otimes k}$ and $v_j\in(\mathbb C^b)^{\otimes k}$. No independence or product condition is imposed between copies within either party.
--
--   A bipartite state is separable if it is a finite convex combination $\sum_j p_j\sigma_j\otimes\tau_j$ of local density matrices, with $p_j\ge0$ and $\sum_jp_j=1$; otherwise it is entangled. Every NPT state is entangled. The exact criterion used in this question defines $k$-copy distillability as existence of a Schmidt-rank-at-most-two unit vector with strictly negative displayed expectation. A state is distillable if such a vector exists for at least one finite $k$; undistillable means none exists at any finite $k$. This finite-matrix definition is the formal target. It agrees with the standard operational notion of obtaining entangled two-qubit states with positive probability from finitely many copies using local operations and classical communication, and hence of distilling Bell pairs at positive asymptotic rate. That interpretation allows two-way classical communication and local ancillary systems, but no quantum communication or extra shared entanglement. The card asks for mathematical existence, not efficient preparation or an algorithm acting on a finite encoding of $\rho$; arbitrary complex matrix entries are allowed.
--
--   Give a complete Lean-checked proof of existence of a single finite-dimensional state satisfying the NPT condition and every quantified rank-two inequality, or a complete Lean-checked proof of the logical negation: for every finite $a,b$ and every NPT density matrix $\rho$, some finite $k$ and eligible unit vector $\psi$ give a strictly negative expectation. In the second outcome, $k$ and the vector may depend on $\rho$, and no universal copy bound is requested. Numerical checks, one fixed copy count, a restricted set of test vectors, or a sequence of different states depending on $k$ do not establish the existential all-copy statement. Positivity and negativity are exact; this yes/no problem has no numerical approximation substitute.
-- source:
--   TCS-6518, NPT bound entanglement, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6518. Michał Horodecki; Paweł Horodecki; Ryszard Horodecki Mixed-state entanglement and distillation: is there a “bound” entanglement in nature?, Physical Review Letters 80, 5239–5242; necessity of NPT for distillation https://arxiv.org/abs/quant-ph/9801069. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Quantum.lean (Atlas500.B.tcs6518).

import Definitions.hex_d0.hex_d0.Def_TCS500_B_Quantum

theorem TCS500.Atlas.TCS6518 :
    Atlas500.B.tcs6518 := by sorry
