-- Prove2me | Theorems.hex_5b.hex_6d.Thm_QuantumOnePCA369_PauliPCA_weyl_dual_inequality
-- name    : QuantumOnePCA369.PauliPCA.weyl_dual_inequality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:39:11.924695+00:00
-- url     : https://prove2.me/theorems/5b6d6d7f-5133-5644-af39-f542804fbce9
-- title:
--   Dual Weyl inequality: $\lambda_i(A)+\lambda_j(B)\le\lambda_{i+j-N}(A+B)$
-- statement:
--   Let $A$ and $B$ be $N\times N$ complex Hermitian matrices, and write $\lambda_1(M)\ge\cdots\ge\lambda_N(M)$ for the eigenvalues of a Hermitian matrix $M$ in decreasing order. Then for all indices $1\le i,j\le N$ with $i+j-N\ge1$,
--
--   $$\lambda_i(A)+\lambda_j(B)\le\lambda_{i+j-N}(A+B).$$
--
--   This is the lower-bound companion of Weyl's inequality `weyl_eigenvalue_inequality`. With $j=N$ it reads $\lambda_i(A+B)\ge\lambda_i(A)+\lambda_{\min}(B)$. In particular $\lambda_i(A+B)\ge\lambda_i(A)$ for $B\succeq0$, and $\lambda_i(A+\xi)\ge\lambda_i(A)-\|\xi\|_\infty$. These are the forms in which the paper lower-bounds the eigenvalues of perturbed and projected matrices in Section 4.
--
--   **Formalization Note** `eigenvalues₀` is indexed from $0$ in decreasing order. In $0$-based indices the statement is $\lambda_i(A)+\lambda_j(B)\le\lambda_k(A+B)$ whenever $k+(N-1)=i+j$. The proof uses the platform theorem `hermitian_courant_fischer`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proofs of Lemma 4.1 (p. 12–13: "By positivity of $\nu$, we note $\lambda_1(\Pi\sigma\Pi)\ge\lambda\|\Pi|\psi\rangle\|_2^2$" and "$\lambda_1(\Pi\sigma\Pi)-\lambda_2(\Pi\sigma\Pi)\ge\Delta-\lambda\|(I-\Pi)|\psi\rangle\|_2^2$") and Lemma 4.2 (p. 13: "By Weyl's inequality and rank-1 interlacing"); dual Weyl inequality (Horn–Johnson, Matrix Analysis, 2nd ed., Theorem 4.3.1, second inequality; Bhatia, Matrix Analysis, Theorem III.2.1).

import Mathlib

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem weyl_dual_inequality :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : (A + B).IsHermitian) (i j k : ℕ) (hi : i < Fintype.card n) (hj : j < Fintype.card n) (hk : k + (Fintype.card n - 1) = i + j), hA.eigenvalues₀ ⟨i, hi⟩ + hB.eigenvalues₀ ⟨j, hj⟩ ≤ hAB.eigenvalues₀ ⟨k, by omega⟩ := by sorry

end QuantumOnePCA369.PauliPCA
