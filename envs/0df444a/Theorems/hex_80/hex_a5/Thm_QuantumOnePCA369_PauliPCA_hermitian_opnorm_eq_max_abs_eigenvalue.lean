-- Prove2me | Theorems.hex_80.hex_a5.Thm_QuantumOnePCA369_PauliPCA_hermitian_opnorm_eq_max_abs_eigenvalue
-- name    : QuantumOnePCA369.PauliPCA.hermitian_opnorm_eq_max_abs_eigenvalue
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:03:44.142126+00:00
-- url     : https://prove2.me/theorems/80a5eff6-369e-5470-b2a1-1f1a4f6f27b3
-- title:
--   $\|A\|_\infty=\max_i|\lambda_i(A)|$ for Hermitian $A$
-- statement:
--   Let $A$ be an $N\times N$ complex Hermitian matrix ($N\ge1$) with eigenvalues $\lambda_1(A)\ge\cdots\ge\lambda_N(A)$, and let $\|A\|_\infty$ be its operator norm with respect to the Euclidean norm on $\mathbb C^N$. Then
--
--   1. every eigenvalue satisfies $|\lambda_i(A)|\le\|A\|_\infty$, and
--   2. the bound is attained: there is an index $i$ with
--
--   $$\|A\|_\infty=|\lambda_i(A)| ,\qquad\text{i.e.}\qquad \|A\|_\infty=\max_{1\le i\le N}|\lambda_i(A)| .$$
--
--   The paper's Section 4 uses this identification repeatedly. In the proof of Lemma 4.1, $\|\Pi\sigma\Pi\|_\infty\ge\lambda\|\Pi|\psi\rangle\|_2^2$ is read as a lower bound on the top eigenvalue of the positive semidefinite matrix $\Pi\sigma\Pi$, and the eigenvalue bound $\lambda_2(\Pi\sigma\Pi)\le\|\Pi\nu\Pi\|_\infty$ is converted into a norm bound. The spectral tolerance $\lambda-\|\nu\|_\infty\ge\Delta$ is a gap condition on eigenvalues for the same reason.
--
--   **Formalization Note** The norm is Mathlib's $L^2$ operator norm on matrices (`Matrix.Norms.L2Operator`). `eigenvalues₀` lists the eigenvalues in decreasing order, indexed from $0$. Nonemptiness of the index type stands for $N\ge1$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Section 4, proof of Lemma 4.1 (pp. 12–13): "$\|\xi\|_\infty=\|\Pi\sigma\Pi\|_\infty\ge\lambda\|\Pi|\psi\rangle\|_2^2$" and "$\lambda_2(\Pi\sigma\Pi)\le\|\Pi\nu\Pi\|_\infty\le\|\nu\|_\infty$", where the Schatten-$\infty$ (operator) norm of a Hermitian matrix is used as its largest absolute eigenvalue; standard fact, e.g. Horn–Johnson, Matrix Analysis, 2nd ed., §5.6 (spectral norm of a normal matrix equals its spectral radius).

import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator

namespace QuantumOnePCA369.PauliPCA

theorem hermitian_opnorm_eq_max_abs_eigenvalue :
    ∀ {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (A : Matrix n n ℂ) (hA : A.IsHermitian), (∀ i, |hA.eigenvalues₀ i| ≤ ‖A‖) ∧ ∃ i, ‖A‖ = |hA.eigenvalues₀ i| := by sorry

end QuantumOnePCA369.PauliPCA
