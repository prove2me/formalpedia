-- Prove2me | Theorems.hex_71.hex_29.Thm_LindbladStructLearn_Supplement_H513_exp_sum_claim
-- name    : LindbladStructLearn.Supplement.H513.exp_sum_claim
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:17:00.279215+00:00
-- url     : https://prove2.me/theorems/712901a6-b25d-5213-ac5b-95720c18b1a0
-- title:
--   Claim 5.17: commutator trace sum bounded by Pauli one-norms
-- statement:
--   This is Claim 5.17 of the source, in the normalized-trace form used in the proof of Lemma 5.14.
--
--   Here, for an $n$-qubit operator $X$, a natural number $m$ and a real $B$, the predicate $\mathrm{PB}(X,m,B)$ means: $X=\sum_{R\in\mathcal P_n}c_R\,\sigma_R$ for some complex coefficients with $\sum_R|c_R|\le B$ and $|\mathrm{supp}(R)|\le m$ whenever $c_R\neq0$. Thus $B$ bounds the Pauli one-norm $\|X\|_{P,1}$ and $m$ bounds the locality of $X$.
--
--   Let $X,Y$ be $n$-qubit operators with $\mathrm{PB}(X,m_X,B_X)$ and $\mathrm{PB}(Y,m_Y,B_Y)$. Then, summing over the pairwise distinct $k$-local Pauli strings $\sigma_Q$ (the index set $\mathcal P_k$ of the Hamiltonian),
--
--   $$
--   \sum_{Q\in\mathcal P_k}\Big|\,\overline{\mathrm{tr}}\big(X\,[\sigma_Q,Y]\big)\Big|\le 2\,B_X\,B_Y ,
--   $$
--
--   where $\overline{\mathrm{tr}}=2^{-n}\mathrm{tr}$ is the normalized trace.
--
--   The bound is used to control the derivative of $E_P(x)$ with respect to the Hamiltonian coefficients, i.e. the Jacobian of the map $F$ in the structure-learning algorithm.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, STOC 2027 submission #322, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/322.pdf, Claim 5.17 (p. 50), eq. (5.166)

import Mathlib
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
theorem exp_sum_claim {n : ℕ} {k : ℕ} {X Y : Op (Qubits n)} {mx my : ℕ} {Bx By : ℝ} (hX : PB X mx Bx) (hY : PB Y my By) :
    ∑ Q : HIdx n k, ‖ntr (X * (pauliMatrix Q.1 * Y - Y * pauliMatrix Q.1))‖ ≤ 2 * Bx * By := by sorry
end LindbladStructLearn.Supplement.H513
