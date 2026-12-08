-- Prove2me | Theorems.hex_4d.hex_cf.Thm_TCS500_Atlas_TCS6895
-- name    : TCS500.Atlas.TCS6895
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:38.139233+00:00
-- url     : https://prove2.me/theorems/4dcfdc3d-b0f2-5347-9d4b-7b7cbe7d883a
-- title:
--   Explicit three-dimensional tensors of superlinear rank (TCS-6895)
-- statement:
--   Do there exist one deterministic multitape Turing machine $A$, a real constant $K>0$ and an integer $a\ge1$ such that, for every $n\ge1$, on input $1^n$ it outputs all entries of a rational tensor $T_n\in\mathbb Q^{n\times n\times n}$ within $K(n+1)^a$ bit operations, and
--
--   $$
--   \forall B\in\mathbb R_{>0}\ \exists N\ge1\ \forall n\ge N:\quad \operatorname{rank}_{\mathbb C}(T_n)\ge Bn?
--   $$
--
--    Here rank is ordinary tensor rank over the complex numbers. Thus the required ratio $\operatorname{rank}_{\mathbb C}(T_n)/n$ tends to infinity, with no prescribed rate.
--
--   A tensor $T\in\mathbb Q^{n\times n\times n}$ is the array $(T_{ijk})_{1\le i,j,k\le n}$, regarded as an element of $\mathbb C^n\otimes\mathbb C^n\otimes\mathbb C^n$ through the usual inclusion of the rationals into the complex numbers. Its ordinary rank is the smallest integer $r\ge0$ for which there are vectors $u^{(s)},v^{(s)},w^{(s)}\in\mathbb C^n$, for $1\le s\le r$, satisfying
--
--
--   $$
--
--   T_{ijk}=\sum_{s=1}^{r}u^{(s)}_i\,v^{(s)}_j\,w^{(s)}_k
--   \quad\text{for every }1\le i,j,k\le n.
--
--   $$
--
--
--   An empty sum is the zero tensor. The factors in a rank decomposition may be arbitrary complex vectors, although the constructed tensor entries are rational. No symmetry is required. The target is not matrix rank of an array rearrangement, slice rank, border rank, or an asymptotic tensor-power rank.
--
--   The machine outputs the $n^3$ entries in lexicographic order of $(i,j,k)$. Each entry is an explicitly written signed binary integer numerator and positive binary integer denominator, with delimiters. All bits are charged, so their total length and each individual entry's bit length are polynomially bounded in $n$. A symbolic power, root-of-unity description, unevaluated arithmetic expression or arbitrary real constant is not a rational-entry output under this convention. All input reading, integer arithmetic, preprocessing and output writing count. The finite program and $K,a$ are independent of $n$; there is no advice, oracle, randomness or uncharged preprocessing.
--
--   The algorithm is required on every positive integer dimension, and the rank guarantee holds for all sufficiently large dimensions for each $B$. The integer threshold $N$ may depend on $B$ and the fixed family; it is not required to be computed. No rank decomposition, rank value or lower-bound certificate is an output requirement for $A$; the rank-growth guarantee must instead be established by the submitted proof. Explicitness here means polynomial time in the dimension to write the whole tensor, not a separate polylogarithmic-time entry-query requirement.
--
--   Give a complete mathematically correct Lean proof of the existence of such a finite construction algorithm, its uniform polynomial bit-cost bound and the entire eventual superlinear rank guarantee, or a complete Lean proof that no such algorithm exists. An existence proof without the construction cost, a fixed constant multiple of the dimension, growth only along an unspecified subsequence, or a conditional lower bound alone does not meet this target. Any growth rate tending to infinity in the displayed normalized rank suffices; a fixed positive power improvement is not required.
-- source:
--   TCS-6895, Explicit three-dimensional tensors of superlinear rank, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6895. Amir Shpilka; Amir Yehudayoff Arithmetic Circuits: A Survey of Recent Results and Open Questions, Section 3.8.2, Tensor Rank; definition of rank, Theorem 3.23 and Open Problem 15, printed page 46 (PDF page 51) https://www.cs.tau.ac.il/~shpilka/publications/SY10.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Circuits.lean (TCS500.Full.D.tensorSuperlinear).

import Definitions.hex_72.hex_be.Def_TCS500_D_Foundations

theorem TCS500.Atlas.TCS6895 :
    TCS500.Full.D.tensorSuperlinear := by sorry
