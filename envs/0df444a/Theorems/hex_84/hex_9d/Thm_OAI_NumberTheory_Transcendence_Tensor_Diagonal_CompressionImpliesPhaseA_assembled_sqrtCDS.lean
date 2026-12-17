-- Prove2me | Theorems.hex_84.hex_9d.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_CompressionImpliesPhaseA_assembled_sqrtCDS
-- name    : OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assembled_sqrtCDS
-- status  : Proved
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:21:01.257404+00:00
-- url     : https://prove2.me/theorems/849da50f-1b57-5b18-86c9-ba0d0cfdf421
-- title:
--   Disk compression approximates a fast host by a sparse phase A sum
-- statement:
--   Suppose bounded disk maps admit uniform compression of their signed partition functions. At every sufficiently large admissible scale, each fast host $F$ has a single small, fast phase A soup $A$ approximating its value to error $1/4$ modulo two on every input.
--
--   $$
--   \forall x\in\{0,1\}^N\ \exists q\in\mathbb Z,\qquad |F(x)-A(x)-2q|\le\tfrac14.
--   $$
--
--   For the integer scale $T$, write $B(i)=2^{iT}$, $N=2^{B(10^6)}$, $P=10^{1000}$ and $G=10^{900}$. The scale is admissible if some integer $h$ satisfies $10^{5000}\le h<T$ and $T^h<2^T$. A fast host contracts integer tables with entries in $\{-1,0,1\}$, one input bit per processor and local digit computations of width $B(50)$ and budget $B(10^{1200})$. A soup sums dyadically weighted products over multisets of rows satisfying a size cap, charge inequalities depending on the input, and a total exponent in $[-N^2,0]$. Phase A allows at most $NB(P+10^{20})$ rows, at most $B(10^{950})$ per key, and sparsity at most $NB(P-G)$ on every valid multiset. Sparsity counts the nonempty groups of rows by key and, within each group, the coordinates of nonzero net charge. The width and local computation budget are $B(1000)$ and $B(10^{200})$.
--
--   The sparsity guarantee is the extra condition needed to reduce the row cap in phase B.
-- source:
--   https://github.com/kevinbogner/sqrt-CDS/blob/37edfaced1acb1d52d74996767aa7fc4be917118/vendor/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean#L132-L136 · Adapted from OpenAI math (Apache 2.0), commit 0a7d702ba75db81ba09de7600adeefcd637588c1.

import Definitions.hex_53.hex_64.Def_SqrtCDS_Grammar

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assembled_sqrtCDS :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA := by sorry
