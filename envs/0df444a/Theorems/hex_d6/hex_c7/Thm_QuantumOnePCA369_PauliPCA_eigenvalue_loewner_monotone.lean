-- Prove2me | Theorems.hex_d6.hex_c7.Thm_QuantumOnePCA369_PauliPCA_eigenvalue_loewner_monotone
-- name    : QuantumOnePCA369.PauliPCA.eigenvalue_loewner_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:50:52.188422+00:00
-- url     : https://prove2.me/theorems/d6c7fd34-9159-58a7-8e2c-b2038394c272
-- title:
--   Weyl monotonicity: $A\preceq B\Rightarrow\lambda_i(A)\le\lambda_i(B)$
-- statement:
--   Let $A$ and $B$ be $N\times N$ complex Hermitian matrices with $A\preceq B$ in the Loewner order, i.e. $B-A$ positive semidefinite. Write $\lambda_1(M)\ge\cdots\ge\lambda_N(M)$ for the eigenvalues in decreasing order. Then for every $i$,
--
--   $$\lambda_i(A)\le\lambda_i(B).$$
--
--   This is Weyl's monotonicity theorem: the ordered eigenvalues are monotone in the Loewner order. In the proof of Lemma 4.2 it turns the operator inequality $(I-\Pi)\nu(I-\Pi)\preceq(I-\Pi)\hat\sigma(I-\Pi)-(I-\Pi)\xi(I-\Pi)$ into a bound on the top eigenvalue of $(I-\Pi)\nu(I-\Pi)$. Combined with `weyl_eigenvalue_inequality`, that bound is at most $\lambda_{k+1}(\hat\sigma)+\|\xi\|_\infty$.
--
--   **Formalization Note** `eigenvalues₀` is indexed from $0$ in decreasing order. The hypothesis $A\preceq B$ is `(B - A).PosSemidef`. The proof uses the platform theorem `hermitian_courant_fischer`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.2 (p. 14): "Note that $(I-\Pi)\nu(I-\Pi)\preceq(I-\Pi)\hat\sigma(I-\Pi)-(I-\Pi)\xi(I-\Pi)$. And hence, $\|(I-\Pi)\nu\|_\infty^2\le\mathrm{tr}(\nu)\cdot\|(I-\Pi)\nu(I-\Pi)\|_\infty\le\dots$", where a Loewner inequality is converted into an eigenvalue (norm) inequality; Weyl's monotonicity theorem (Horn–Johnson, Matrix Analysis, 2nd ed., Corollary 4.3.12).

import Mathlib

open Matrix ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem eigenvalue_loewner_monotone :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian), (B - A).PosSemidef → ∀ (i : Fin (Fintype.card n)), hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i := by sorry

end QuantumOnePCA369.PauliPCA
