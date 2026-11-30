-- Prove2me | Theorems.hex_85.hex_13.Thm_LindbladStructLearn_Supplement_H513_PB_ad_iter
-- name    : LindbladStructLearn.Supplement.H513.PB_ad_iter
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:05:47.556606+00:00
-- url     : https://prove2.me/theorems/8513cc09-a86b-56e5-8917-e6770514932d
-- title:
--   Lemma 5.15: Pauli one-norm of nested commutators
-- statement:
--   This is Lemma 5.15 of the source (in a form allowing general starting operators and complex coefficients).
--
--   Here, for an $n$-qubit operator $X$, a natural number $m$ and a real $B$, the predicate $\mathrm{PB}(X,m,B)$ means: $X=\sum_{R\in\mathcal P_n}c_R\,\sigma_R$ for some complex coefficients with $\sum_R|c_R|\le B$ and $|\mathrm{supp}(R)|\le m$ whenever $c_R\neq0$. Thus $B$ bounds the Pauli one-norm $\|X\|_{P,1}$ and $m$ bounds the locality of $X$.
--
--   Let $x\in\mathbb C^{\mathcal P_k}$ be a coefficient vector on $k$-local Paulis with local one-norm $\|x\|_{B1}\le G$ (the largest, over qubits $i$, of $\sum_{Q:\,i\in\mathrm{supp}\,Q}|x_Q|$), and let $A(x)=\sum_Q x_Q\sigma_Q$. If $\mathrm{PB}(X,m,B)$, then for every $j\ge0$ the $j$-fold commutator $\mathrm{ad}_{A(x)}^{j}(X)=[A(x),[A(x),\dots,[A(x),X]\dots]]$ satisfies
--
--   $$
--   \mathrm{PB}\Big(\mathrm{ad}_{A(x)}^{j}(X),\; m+jk,\; B\prod_{i=0}^{j-1}2\,(m+ik)\,G\Big).
--   $$
--
--   For $X=\sigma_Q$ with $|\mathrm{supp}\,Q|\le k$ (so $m=k$, $B=1$) this gives locality $k(j+1)$ and one-norm at most $\prod_{i<j}2k(i+1)G=j!\,(2kG)^j$, which is eq. (5.153). The bound controls the Taylor coefficients of $e^{-itH}\sigma_Q e^{itH}$ in the analysis of real-time Hamiltonian structure learning.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, STOC 2027 submission #322, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/322.pdf, Lemma 5.15 (pp. 49–50), eq. (5.153)

import Mathlib
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
theorem PB_ad_iter {n : ℕ} {k : ℕ} (x : HIdx n k → ℂ) (G : ℝ) (hG : b1Norm (hamVec x) ≤ G) :
    ∀ (j : ℕ) {X : Op (Qubits n)} {m : ℕ} {B : ℝ}, PB X m B →
      PB ((adA x)^[j] X) (m + j * k) (B * ∏ i ∈ Finset.range j, (2 * (m + i * k : ℕ) * G)) := by sorry
end LindbladStructLearn.Supplement.H513
