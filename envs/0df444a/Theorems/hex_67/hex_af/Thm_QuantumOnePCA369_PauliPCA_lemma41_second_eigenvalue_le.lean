-- Prove2me | Theorems.hex_67.hex_af.Thm_QuantumOnePCA369_PauliPCA_lemma41_second_eigenvalue_le
-- name    : QuantumOnePCA369.PauliPCA.lemma41_second_eigenvalue_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:16:33.553449+00:00
-- url     : https://prove2.me/theorems/67af10a1-3075-55c6-9ab3-3733f7998f65
-- title:
--   Lemma 4.1 step: $\lambda_2(\Pi\sigma\Pi)\le\|\Pi\nu\Pi\|_\infty\le\|\nu\|_\infty$
-- statement:
--   Let $|\psi\rangle\in\mathbb C^d$, $\lambda\in\mathbb R$, let $\nu$ be a Hermitian $d\times d$ matrix, and let $\Pi$ be an orthogonal projection ($\Pi^\dagger=\Pi$, $\Pi^2=\Pi$). Put $\sigma=\lambda|\psi\rangle\langle\psi|+\nu$ and assume $d\ge2$. Then the second largest eigenvalue of the compression $\Pi\sigma\Pi$ satisfies
--
--   $$\lambda_2(\Pi\sigma\Pi)\ \le\ \|\Pi\nu\Pi\|_\infty\ \le\ \|\nu\|_\infty .$$
--
--   This is the rank-one interlacing step in the proof of Lemma 4.1. Compressing the spike $\lambda|\psi\rangle\langle\psi|$ leaves a rank-one perturbation $\lambda\,\Pi|\psi\rangle\langle\psi|\Pi$ of $\Pi\nu\Pi$, which can raise only the top eigenvalue. Together with $\lambda_1(\Pi\sigma\Pi)\ge\lambda\|\Pi|\psi\rangle\|_2^2$ (`lemma41_top_eigenvalue_ge`) and the spectral tolerance $\lambda-\|\nu\|_\infty\ge\Delta$, it gives the gap $\lambda_1(\Pi\sigma\Pi)-\lambda_2(\Pi\sigma\Pi)\ge\Delta-\lambda\|(I-\Pi)|\psi\rangle\|_2^2$ used in Davis–Kahan.
--
--   **Formalization Note** $\lambda_2$ is `hH.eigenvalues₀ ⟨1, h1⟩` (decreasing order, indexed from $0$). The norm is the $L^2$ operator norm. Positivity of $\nu$ is not needed for this step. The proof uses the platform theorems `rank_one_shifted_weyl`, `hermitian_opnorm_eq_max_abs_eigenvalue` and `orth_projection_compression_opnorm`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.1 (p. 13): "Next, by rank-1 interlacing, $\lambda_2(\Pi\sigma\Pi)\le\|\Pi\nu\Pi\|_\infty\le\|\nu\|_\infty$."

import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator

namespace QuantumOnePCA369.PauliPCA

theorem lemma41_second_eigenvalue_le :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ι → ℂ) (lam : ℝ) (ν P : Matrix ι ι ℂ), ν.IsHermitian → Pᴴ = P → P * P = P → ∀ (hH : (P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P).IsHermitian) (h1 : 1 < Fintype.card ι), hH.eigenvalues₀ ⟨1, h1⟩ ≤ ‖P * ν * P‖ ∧ ‖P * ν * P‖ ≤ ‖ν‖ := by sorry

end QuantumOnePCA369.PauliPCA
