-- Prove2me | Theorems.hex_8e.hex_66.Thm_QuantumOnePCA369_PauliPCA_psd_opnorm_eq_top_eigenvalue
-- name    : QuantumOnePCA369.PauliPCA.psd_opnorm_eq_top_eigenvalue
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:05:44.490521+00:00
-- url     : https://prove2.me/theorems/8e66288e-d38f-5f3f-b0a3-d4ae1bf7c0d5
-- title:
--   $\|A\|_\infty=\lambda_1(A)$ for $A\succeq0$
-- statement:
--   Let $A$ be an $N\times N$ complex positive semidefinite matrix with $N\ge1$, and let $\lambda_1(A)\ge\lambda_2(A)\ge\cdots\ge\lambda_N(A)\ge0$ be its eigenvalues. Then its operator norm (with respect to the Euclidean norm) is its largest eigenvalue:
--
--   $$\|A\|_\infty=\lambda_1(A).$$
--
--   Section 4 of the paper applies this to positive semidefinite matrices such as $\Pi\sigma\Pi$ in the proof of Lemma 4.1. There the lower bound $\lambda_1(\Pi\sigma\Pi)\ge\lambda\|\Pi|\psi\rangle\|_2^2$ is read as $\|\Pi\sigma\Pi\|_\infty\ge\lambda\|\Pi|\psi\rangle\|_2^2$, and conversely. It is the positive semidefinite case of `hermitian_opnorm_eq_max_abs_eigenvalue`.
--
--   **Formalization Note** The norm is Mathlib's $L^2$ operator norm on matrices (`Matrix.Norms.L2Operator`). `eigenvalues₀` lists the eigenvalues in decreasing order indexed from $0$, so $\lambda_1(A)$ is `eigenvalues₀ ⟨0, h0⟩`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Section 4, proof of Lemma 4.1 (p. 12): "$\|\xi\|_\infty=\|\Pi\sigma\Pi\|_\infty\ge\lambda\|\Pi|\psi\rangle\|_2^2$" and "By positivity of $\nu$, we note $\lambda_1(\Pi\sigma\Pi)\ge\lambda\|\Pi|\psi\rangle\|_2^2$", where for the positive semidefinite matrix $\Pi\sigma\Pi$ the operator norm and the top eigenvalue $\lambda_1$ are used interchangeably; standard fact (Horn–Johnson, Matrix Analysis, 2nd ed., §5.6).

import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem psd_opnorm_eq_top_eigenvalue :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.PosSemidef) (h0 : 0 < Fintype.card n), ‖A‖ = hA.isHermitian.eigenvalues₀ ⟨0, h0⟩ := by sorry

end QuantumOnePCA369.PauliPCA
