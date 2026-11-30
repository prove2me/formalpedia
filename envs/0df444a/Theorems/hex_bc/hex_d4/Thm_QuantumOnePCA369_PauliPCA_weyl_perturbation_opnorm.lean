-- Prove2me | Theorems.hex_bc.hex_d4.Thm_QuantumOnePCA369_PauliPCA_weyl_perturbation_opnorm
-- name    : QuantumOnePCA369.PauliPCA.weyl_perturbation_opnorm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:10:41.296839+00:00
-- url     : https://prove2.me/theorems/bcd4243e-975d-5cbf-9dd9-2b34d629d7da
-- title:
--   Weyl perturbation: $|\lambda_j(A+\xi)-\lambda_j(A)|\le\|\xi\|_\infty$
-- statement:
--   Let $A$ and $\xi$ be $N\times N$ complex Hermitian matrices, and write $\lambda_1(M)\ge\cdots\ge\lambda_N(M)$ for the eigenvalues of a Hermitian matrix $M$ in decreasing order. Let $\|\xi\|_\infty$ be the spectral norm, the operator norm of $\xi$ on $\ell^2$. Then for every $j$,
--
--   $$\big|\lambda_j(A+\xi)-\lambda_j(A)\big|\le\|\xi\|_\infty .$$
--
--   This is Weyl's perturbation theorem: each ordered eigenvalue is a $1$-Lipschitz function of a Hermitian matrix in the spectral norm. The paper uses it in the proof of Lemma 4.2 to compare the $(k+1)$-st eigenvalue of the noisy estimate $\hat\sigma=\sigma+\xi$ with that of $\sigma$.
--
--   **Formalization Note** `eigenvalues₀` is indexed from $0$ in decreasing order. `‖ξ‖` is Mathlib's $\ell^2$ operator norm on matrices (scope `Matrix.Norms.L2Operator`). The proof uses the platform theorems `weyl_eigenvalue_inequality` and `hermitian_courant_fischer`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.2 (p. 13): "By Weyl's inequality and rank-1 interlacing, $\lambda_{k+1}(\hat\sigma)\le\lambda_{k+1}(\sigma)+\|\xi\|_\infty$", where $\hat\sigma=\sigma+\xi$ with $\xi$ Hermitian; Weyl's perturbation theorem (Horn–Johnson, Matrix Analysis, 2nd ed., Corollary 4.3.15; Bhatia, Matrix Analysis, Corollary III.2.6).

import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator

namespace QuantumOnePCA369.PauliPCA

theorem weyl_perturbation_opnorm :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (A ξ : Matrix n n ℂ) (hA : A.IsHermitian), ξ.IsHermitian → ∀ (hAξ : (A + ξ).IsHermitian) (j : Fin (Fintype.card n)), |hAξ.eigenvalues₀ j - hA.eigenvalues₀ j| ≤ ‖ξ‖ := by sorry

end QuantumOnePCA369.PauliPCA
