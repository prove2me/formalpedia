-- Prove2me | Theorems.hex_b1.hex_87.Thm_QuantumOnePCA369_PauliPCA_spiked_model_spectrum
-- name    : QuantumOnePCA369.PauliPCA.spiked_model_spectrum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:54:47.552128+00:00
-- url     : https://prove2.me/theorems/b187ae90-a9ce-5297-a406-2071e452717c
-- title:
--   Spiked model: $\lambda_1(\lambda\psi\psi^\dagger+\nu)=\lambda$, $\lambda_2\le\|\nu\|_\infty$
-- statement:
--   Let $\rho=\lambda|\psi\rangle\langle\psi|+\nu$ be an $N\times N$ Hermitian matrix ($N\ge2$), where $|\psi\rangle$ is a unit vector, $\nu\succeq0$, $\langle\psi|\nu|\psi\rangle=0$, and $\|\nu\|_\infty\le\lambda$. Then the two largest eigenvalues of $\rho$ satisfy
--
--   $$\lambda_1(\rho)=\lambda,\qquad\lambda_2(\rho)\le\|\nu\|_\infty .$$
--
--   In particular the eigengap is at least the spectral tolerance of Lemma 4.1:
--
--   $$\lambda_1(\rho)-\lambda_2(\rho)\ \ge\ \lambda-\|\nu\|_\infty .$$
--
--   This links the "spiked" form $\sigma=\lambda|\psi\rangle\langle\psi|+\nu$ of Lemmas 4.1 and 4.2 to the spectral data of the state. The spike strength $\lambda$ is exactly the top eigenvalue, and the condition $\lambda-\|\nu\|_\infty\ge\Delta$ forces a top-eigenvalue gap of at least $\Delta$.
--
--   **Formalization Note** `eigenvalues₀` is in decreasing order, indexed from $0$. The norm is the $L^2$ operator norm. The proof uses the platform theorems `projected_top_infidelity_bound` (upper bound on $\langle\phi|\rho|\phi\rangle$), `hermitian_rayleigh_bounds`, `rank_one_shifted_weyl` and `hermitian_opnorm_eq_max_abs_eigenvalue`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Lemma 4.1 (p. 12): "Let $\sigma\in\mathbb C^{d\times d}$ be a matrix of the form $\sigma=\lambda|\psi\rangle\langle\psi|+\nu$, for a unit vector $|\psi\rangle$, $\lambda>0$, and $\nu\succeq0$ satisfying a spectral tolerance $\langle\psi|\nu|\psi\rangle=0$, $\lambda-\|\nu\|_\infty\ge\Delta>0$", and its use in Lemma 4.3 with $\rho=\lambda|\psi\rangle\langle\psi|+\nu$, where $\lambda$ is the top eigenvalue and $\Delta$ the spectral gap of $\rho$.

import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem spiked_model_spectrum :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (ψ : n → ℂ) (lam : ℝ) (ν : Matrix n n ℂ) (hρ : ((lam : ℂ) • vecMulVec ψ (star ψ) + ν).IsHermitian) (h1 : 1 < Fintype.card n), star ψ ⬝ᵥ ψ = 1 → ν.PosSemidef → star ψ ⬝ᵥ (ν *ᵥ ψ) = 0 → ‖ν‖ ≤ lam → hρ.eigenvalues₀ ⟨0, by omega⟩ = lam ∧ hρ.eigenvalues₀ ⟨1, h1⟩ ≤ ‖ν‖ := by sorry

end QuantumOnePCA369.PauliPCA
