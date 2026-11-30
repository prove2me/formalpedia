-- Prove2me | Theorems.hex_82.hex_1f.Thm_QuantumOnePCA369_PauliPCA_weyl_eigenvalue_inequality
-- name    : QuantumOnePCA369.PauliPCA.weyl_eigenvalue_inequality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:36:07.095846+00:00
-- url     : https://prove2.me/theorems/821f6e1f-fe33-56f1-bfb1-a3373ce3d509
-- title:
--   Weyl's inequality: $\lambda_{i+j-1}(A+B)\le\lambda_i(A)+\lambda_j(B)$
-- statement:
--   Let $A$ and $B$ be $N\times N$ complex Hermitian matrices, and write $\lambda_1(M)\ge\lambda_2(M)\ge\cdots\ge\lambda_N(M)$ for the eigenvalues of a Hermitian matrix $M$ in decreasing order. Then for all indices $i,j\ge1$ with $i+j-1\le N$,
--
--   $$\lambda_{i+j-1}(A+B)\le\lambda_i(A)+\lambda_j(B).$$
--
--   This is Weyl's inequality. With $j=1$ it reads $\lambda_i(A+B)\le\lambda_i(A)+\lambda_1(B)\le\lambda_i(A)+\|B\|_\infty$. The paper uses it in exactly this form in the proof of Lemma 4.2: the $(k+1)$-st eigenvalue of the noisy estimate $\hat\sigma=\sigma+\xi$ exceeds that of $\sigma$ by at most $\|\xi\|_\infty$. With $j=2$ and $B$ of rank one it also gives rank-one interlacing.
--
--   **Formalization Note** `eigenvalues₀` is indexed from $0$ in decreasing order. So the Lean statement `hAB.eigenvalues₀ ⟨i + j, _⟩ ≤ hA.eigenvalues₀ ⟨i, _⟩ + hB.eigenvalues₀ ⟨j, _⟩` with $i+j<N$ is the displayed inequality for the $1$-based indices $i+1$ and $j+1$. The proof uses the platform theorem `hermitian_courant_fischer`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.2 (p. 13): "By Weyl's inequality and rank-1 interlacing, $\lambda_{k+1}(\hat\sigma)\le\lambda_{k+1}(\sigma)+\|\xi\|_\infty$"; Weyl's inequality for eigenvalues of sums of Hermitian matrices (Horn–Johnson, Matrix Analysis, 2nd ed., Theorem 4.3.1 and Corollary 4.3.15; Weyl 1912).

import Mathlib

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem weyl_eigenvalue_inequality :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : (A + B).IsHermitian) (i j : ℕ) (hij : i + j < Fintype.card n), hAB.eigenvalues₀ ⟨i + j, hij⟩ ≤ hA.eigenvalues₀ ⟨i, by omega⟩ + hB.eigenvalues₀ ⟨j, by omega⟩ := by sorry

end QuantumOnePCA369.PauliPCA
