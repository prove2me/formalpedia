-- Prove2me | Theorems.hex_4d.hex_31.Thm_TCS500_Atlas_TCS7006
-- name    : TCS500.Atlas.TCS7006
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:28.79406+00:00
-- url     : https://prove2.me/theorems/4d317e75-3355-5723-8f85-3987b9ee08a3
-- title:
--   Optimal input-sparsity subspace embeddings (TCS-7006)
-- statement:
--   Is the optimal-dimension sparse oblivious subspace-embedding conjecture true? Precisely, does there exist a universal constant $C\ge1$ such that for every pair of integers $n\ge d\ge1$ and every $0<\varepsilon,\delta\le1/3$, there are an integer $m$ and a probability distribution $\mathcal D$ over real $m\times n$ matrices with
--
--   $$
--   1\le m\le\left\lceil C\,\frac{d+\log(1/\delta)}{\varepsilon^2}\right\rceil,\qquad s=\left\lceil C\,\frac{\log(d/\delta)}{\varepsilon}\right\rceil,
--   $$
--
--    such that every matrix in the support has at most $s$ nonzero entries per column and, for every $d$-dimensional linear subspace $W\subseteq\mathbb R^n$,
--
--   $$
--   \Pr_{\Pi\sim\mathcal D}\bigl[\ \forall x\in W:\ (1-\varepsilon)\|x\|_2\le\|\Pi x\|_2\le(1+\varepsilon)\|x\|_2\ \bigr]\ge1-\delta?
--   $$
--
--    The row and column-sparsity bounds must hold simultaneously, with no additional growing factors.
--
--   The ambient dimension is $n$, the subspace dimension is $d$, and the reduced dimension is $m$. All logarithms are natural logarithms; changing the base changes only the universal constant. For $x\in\mathbb R^n$, $\|x\|_2=(\sum_{j=1}^n x_j^2)^{1/2}$. A linear subspace $W$ is closed under real linear combinations and has a basis of exactly $d$ linearly independent vectors. Its embedding is the linear map $x\mapsto\Pi x$. The distribution is a Borel probability measure on the finite-dimensional real matrix space and is supported on matrices satisfying the per-column sparsity bound. Different matrix entries need not be independent; neither a particular sparsity pattern nor a particular distribution of nonzero values is prescribed. The same $\mathcal D$, chosen from $n,d,\varepsilon,\delta$ alone, must satisfy the probability guarantee for every fixed $W$. It cannot depend on a basis or other information about $W$. The order of quantifiers is $\forall(n,d,\varepsilon,\delta)\ \exists(m,\mathcal D)\ \forall W$; this does not require one sampled matrix to succeed simultaneously for all subspaces. Inside the success event, however, the inequalities must hold simultaneously for every vector of the chosen subspace, rather than separately with fresh randomness for each vector. The failure probability is $\delta$ for the entire subspace. The statement is distributional existence, with one universal dimension/sparsity constant, and does not require a finite-bit sampling algorithm or bit-complexity bound for arbitrary real entries. This is the explicit dimension-and-sparsity conjecture underlying the source’s input-sparsity application-time discussion. The accuracy and confidence regime $0<\varepsilon,\delta\le1/3$ is fixed explicitly; neither parameter is assumed to be inverse polynomial in $d$. There is no restriction relating $n$ to the desired row bound, and $m$ is permitted to exceed $n$ when the parameter bound does. For an $n\times d$ input matrix $A$, $\operatorname{nnz}(A)$ denotes the number of its nonzero entries. Column sparsity controls the number of scalar contributions needed to form $\Pi A$; this motivates the running-time terminology but is not an extra end-to-end bit-time requirement.
--
--   Give a complete mathematically correct Lean-checked proof of the quantified existence statement, or of its logical negation. A positive proof must give the simultaneous row and column-sparsity bounds for all stated parameter values and a distribution independent of the target subspace. Constants may not depend on $n,d,\varepsilon,\delta$. Bounds with extra logarithmic or sub-polylogarithmic factors, only inverse-polynomial failure probabilities, or only inverse-polynomial accuracy do not establish this exact target. A construction chosen after examining the subspace, a guarantee for a finite list of vectors, or a failure example for a single proposed distribution does not settle the general conjecture.
-- source:
--   TCS-7006, Optimal input-sparsity subspace embeddings, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7006. David P. Woodruff Sketching as a Tool for Numerical Linear Algebra, v3 submitted 10 February 2015, PDF dated 11 February; monograph volume 10(1–2), 2014; Section 2.1, Theorem 10 and following conjecture on printed pages 19–20 https://arxiv.org/abs/1411.4357v3. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Polyhedra.lean (Atlas500.B.tcs7006).

import Definitions.hex_85.hex_75.Def_TCS500_B_OracleGeometry

theorem TCS500.Atlas.TCS7006 :
    Atlas500.B.tcs7006 := by sorry
