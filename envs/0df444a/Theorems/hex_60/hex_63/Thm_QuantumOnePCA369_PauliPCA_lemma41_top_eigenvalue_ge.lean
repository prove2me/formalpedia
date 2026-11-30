-- Prove2me | Theorems.hex_60.hex_63.Thm_QuantumOnePCA369_PauliPCA_lemma41_top_eigenvalue_ge
-- name    : QuantumOnePCA369.PauliPCA.lemma41_top_eigenvalue_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:14:28.454506+00:00
-- url     : https://prove2.me/theorems/60636c04-8a01-57b7-834d-bcfe8f7bb8eb
-- title:
--   Lemma 4.1 step: $\lambda_1(\Pi\sigma\Pi)\ge\lambda\|\Pi|\psi\rangle\|_2^2$
-- statement:
--   Let $|\psi\rangle\in\mathbb C^d$, $\lambda\ge0$, $\nu\succeq0$, and let $\Pi$ be an orthogonal projection ($\Pi^\dagger=\Pi$, $\Pi^2=\Pi$). Put $\sigma=\lambda|\psi\rangle\langle\psi|+\nu$. Then the top eigenvalue of the compression $\Pi\sigma\Pi$ satisfies
--
--   $$\lambda_1(\Pi\sigma\Pi)\ \ge\ \lambda\,\|\Pi|\psi\rangle\|_2^2 .$$
--
--   This is the first spectral estimate in the proof of Lemma 4.1 (the projected Davis–Kahan bound). It says that the compressed spike $\Pi\sigma\Pi$ still has a large top eigenvalue whenever $\Pi$ keeps a large part of the signal direction $|\psi\rangle$. Combined with the upper bound $\lambda_1(\Pi\sigma\Pi)\le\lambda|\langle\psi|\phi\rangle|^2+\|\nu\|_\infty(1-|\langle\phi|\psi\rangle|^2)$, it gives the infidelity bound $1-|\langle\phi|\psi\rangle|^2\le\frac{\lambda}{\Delta}\|(I-\Pi)|\psi\rangle\|_2^2$.
--
--   **Formalization Note** $\lambda_1(\Pi\sigma\Pi)$ is `hH.eigenvalues₀ ⟨0, h0⟩` for any Hermiticity proof `hH` of the compression; `eigenvalues₀` is in decreasing order. $\|\Pi|\psi\rangle\|_2^2$ is `(star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ)).re`. The proof combines the platform theorems `projected_top_eigenvalue_lower` and `hermitian_rayleigh_bounds`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.1 (p. 12): "Let $|\phi\rangle$ be a top eigenvector of $\Pi\sigma\Pi$. By positivity of $\nu$, we note $\lambda_1(\Pi\sigma\Pi)\ge\lambda\|\Pi|\psi\rangle\|_2^2$."

import Mathlib

open Matrix
open scoped ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem lemma41_top_eigenvalue_ge :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ι → ℂ) (lam : ℝ) (ν P : Matrix ι ι ℂ), 0 ≤ lam → ν.PosSemidef → Pᴴ = P → P * P = P → ∀ (hH : (P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P).IsHermitian) (h0 : 0 < Fintype.card ι), lam * (star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ)).re ≤ hH.eigenvalues₀ ⟨0, h0⟩ := by sorry

end QuantumOnePCA369.PauliPCA
