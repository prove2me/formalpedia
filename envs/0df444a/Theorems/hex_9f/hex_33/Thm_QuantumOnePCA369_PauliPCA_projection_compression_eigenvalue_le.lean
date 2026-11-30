-- Prove2me | Theorems.hex_9f.hex_33.Thm_QuantumOnePCA369_PauliPCA_projection_compression_eigenvalue_le
-- name    : QuantumOnePCA369.PauliPCA.projection_compression_eigenvalue_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:17:48.280388+00:00
-- url     : https://prove2.me/theorems/9f335a64-cd5b-5225-b98e-6d4d2a4cb83e
-- title:
--   Compression by a projection: $\lambda_j(PAP)\le\lambda_j(A)$ for $A\succeq0$
-- statement:
--   Let $A$ be a positive semidefinite $N\times N$ complex matrix, and let $P$ be an orthogonal projection ($P^\dagger=P$, $P^2=P$). Write $\lambda_1\ge\lambda_2\ge\cdots\ge\lambda_N$ for eigenvalues in decreasing order. Then for every $j$,
--
--   $$\lambda_j(PAP)\le\lambda_j(A).$$
--
--   For $j=1$ this is $\|PAP\|_\infty\le\|A\|_\infty$. The paper uses it in the proof of Lemma 4.1 as $\|\Pi\nu\Pi\|_\infty\le\|\nu\|_\infty$ for the noise part $\nu\succeq0$ of $\sigma=\lambda|\psi\rangle\langle\psi|+\nu$. This bounds $\lambda_2(\Pi\sigma\Pi)$, and with it the spectral gap of the projected matrix.
--
--   **Formalization Note** `eigenvalues₀` is indexed from $0$, so index `j` is $\lambda_{j+1}$. Positive semidefiniteness is needed: for $A=-I$ and $P=0$ the inequality $0\le-1$ fails. The proof uses the platform theorem `hermitian_courant_fischer`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.1 (p. 13): "Next, by rank-1 interlacing, $\lambda_2(\Pi\sigma\Pi)\le\|\Pi\nu\Pi\|_\infty\le\|\nu\|_\infty$". This theorem is the second inequality, and its analogue for every ordered eigenvalue.

import Mathlib

open Matrix ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem projection_compression_eigenvalue_le :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (A P : Matrix n n ℂ), A.PosSemidef → Pᴴ = P → P * P = P → ∀ (hA : A.IsHermitian) (hPAP : (P * A * P).IsHermitian) (j : Fin (Fintype.card n)), hPAP.eigenvalues₀ j ≤ hA.eigenvalues₀ j := by sorry

end QuantumOnePCA369.PauliPCA
