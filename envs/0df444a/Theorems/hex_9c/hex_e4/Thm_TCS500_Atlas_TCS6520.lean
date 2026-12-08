-- Prove2me | Theorems.hex_9c.hex_e4.Thm_TCS500_Atlas_TCS6520
-- name    : TCS500.Atlas.TCS6520
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:40.282534+00:00
-- url     : https://prove2.me/theorems/9ce4798a-f0f8-5ade-822c-17106a53d0eb
-- title:
--   Computability of quantum channel capacity (TCS-6520)
-- statement:
--   Does there exist a single deterministic classical Turing algorithm that, for every valid finite description of a memoryless finite-dimensional quantum channel $\Phi$ specified below and every positive rational $\varepsilon$, halts and outputs a rational $r$ satisfying $|r-Q(\Phi)|\le\varepsilon$? Here $Q$ is unassisted, vanishing-error quantum capacity in qubits per channel use. The algorithm must work for all valid descriptions and all positive requested accuracies; there is no time or space bound beyond eventual halting.
--
--   The input consists of positive integers $d_A,d_B$, a finite program $P$ for an ordinary deterministic Turing machine, and a positive rational $\varepsilon$. Integers use binary notation and a rational uses a signed binary numerator and a positive binary denominator. Programs use one fixed effective encoding over a finite alphabet; choosing a different standard encoding only changes effective translations. Write $A=\mathbb C^{d_A}$, $B=\mathbb C^{d_B}$. The program $P$, on every positive integer input $m$, is promised to halt and output a complex matrix $J_m$ of order $d_Ad_B$, with rational real and imaginary entries in this encoding. There is a matrix $J$ such that, for every entry, both its real and imaginary parts differ from those of $J_m$ by at most $2^{-m}$. No additional time bound on $P$ is promised. The approximating matrices themselves need not be positive or trace preserving.
--
--   Index matrix entries by pairs $(i,u)$, with $1\le i\le d_A$ and $1\le u\le d_B$. The limiting matrix is promised to be positive semidefinite and to satisfy
--
--   $$
--   \sum_{u=1}^{d_B}J_{(i,u),(j,u)}=\delta_{ij}\qquad(1\le i,j\le d_A),
--   $$
--
--    where $\delta_{ij}$ is one if $i=j$ and zero otherwise. These conditions say $\operatorname{Tr}_B J=I_A$. They make $J$ the unnormalized Choi matrix of the unique CPTP channel defined on matrix units by $[\Phi(|i\rangle\langle j|)]_{u,v}=J_{(i,u),(j,v)}$ and extended complex-linearly. Equivalently, $J=\sum_{i,j}|i\rangle\langle j|\otimes\Phi(|i\rangle\langle j|)$. The guarantee supplies effective approximation of arbitrary computable complex entries; algebraic-entry channels and ordinary finite circuits over computable gates are included. The algorithm receives the program's finite code and may execute it. It receives no oracle deciding equality, positivity or ordering of arbitrary computable real numbers.
--
--   All guarantees for the requested capacity algorithm apply only to inputs satisfying these promises. It need not recognize validity and has no prescribed behavior on invalid descriptions. Every valid program describing the same channel must yield an approximation to that channel's same capacity, though the output rational and running time may differ between programs. The description specifies the channel, not a particular encoder or decoder.
--
--   A density matrix on $\mathbb C^d$ is a Hermitian matrix $\rho=\rho^\dagger$ satisfying $v^\dagger\rho v\ge0$ for every vector $v$ and $\operatorname{Tr}\rho=1$. Dagger denotes conjugate transpose and trace is the sum of diagonal entries. A quantum channel from $\mathbb C^a$ to $\mathbb C^b$ is a complex-linear map on matrices of the form $\Psi(X)=\sum_j K_jXK_j^\dagger$, with finitely many $b$-by-$a$ matrices obeying $\sum_j K_j^\dagger K_j=I_a$. These are precisely the completely positive trace-preserving maps, abbreviated CPTP. Matrices in coding operations may have arbitrary complex entries. Memorylessness means that $n$ uses of a fixed channel $\Phi:A\to B$ act as the tensor power $\Phi^{\otimes n}$, with independent noise and the same channel on every use.
--
--   For each integer $n\ge1$, a code consists of a nonnegative integer $k_n$, a CPTP encoder $E_n$ from $k_n$ qubits to $A^{\otimes n}$, and a CPTP decoder $D_n$ from $B^{\otimes n}$ to $k_n$ qubits. A qubit is a copy of $\mathbb C^2$, so the message space has dimension $2^{k_n}$. Let
--
--   $$
--   |\Omega_k\rangle=2^{-k/2}\sum_{x\in\{0,1\}^k}|x\rangle_R\otimes|x\rangle_M
--   $$
--
--    be a maximally entangled unit vector between an untouched reference register $R$ and a message register $M$, each of dimension $2^k$. For $k=0$, both spaces are one-dimensional and the sum has one term. The entanglement fidelity of a code is
--
--   $$
--   F_n=\langle\Omega_{k_n}|\bigl[\operatorname{id}_R\otimes(D_n\circ\Phi^{\otimes n}\circ E_n)\bigr](|\Omega_{k_n}\rangle\langle\Omega_{k_n}|)|\Omega_{k_n}\rangle.
--   $$
--
--    The identity map leaves the reference unchanged, and $\circ$ denotes composition, with the rightmost operation applied first. This tests preservation of quantum information and its correlations, rather than only classical basis labels.
--
--   A real rate $r\ge0$ is achievable if there is a sequence of these codes, one for every $n\ge1$, such that $F_n\to1$ and $\liminf_{n\to\infty}k_n/n\ge r$. Define $Q(\Phi)$ as the supremum of achievable rates, in qubits per channel use. Rate zero is always achievable. The encoder and decoder may jointly process their entire blocks, use local ancillary systems and discard local systems. There is no bound on their computation or circuit sizes and no uniformity requirement on the sequence of codes. They depend on the channel but not on the unknown input message state. No preshared entanglement, additional classical communication, feedback or auxiliary quantum channel is supplied. The reference in the fidelity test is a mathematical test system, not a communication resource. The whole coding map is trace preserving: postselecting a successful event for free is not allowed. This is asymptotic, vanishing-error, unassisted quantum transmission capacity.
--
--   Give a complete Lean-checked proof of the existence of such an algorithm, including its termination and additive error guarantee for every valid description and every positive rational $\varepsilon$, or a complete Lean-checked proof that no such single algorithm exists in the specified input representation. The negative alternative means that every candidate algorithm fails termination or the error guarantee on at least one promised input and requested accuracy. The yes/no assertion quantifies over all requested accuracies; a fixed $1/100$ error guarantee is not a replacement for it. A regularized formula without a finite stopping guarantee, polynomial-time hardness, or undecidability for an assisted, zero-error or memoryful capacity does not answer this question. Nor would undecidability of the exact predicate $Q(\Phi)=0$ alone rule out additive approximation.
-- source:
--   TCS-6520, Computability of quantum channel capacity, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6520. Igor Devetak The private classical capacity and quantum capacity of a quantum channel, IEEE Transactions on Information Theory 51(1), 44–55, 2005; checked arXiv v6, Section 5, Proposition 7 and operational entanglement-fidelity definition. https://arxiv.org/abs/quant-ph/0304127. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Channels.lean (Atlas500.B.tcs6520).

import Definitions.hex_d0.hex_d0.Def_TCS500_B_Quantum

theorem TCS500.Atlas.TCS6520 :
    Atlas500.B.tcs6520 := by sorry
