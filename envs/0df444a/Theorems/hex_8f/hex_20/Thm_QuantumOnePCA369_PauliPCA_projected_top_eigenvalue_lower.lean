-- Prove2me | Theorems.hex_8f.hex_20.Thm_QuantumOnePCA369_PauliPCA_projected_top_eigenvalue_lower
-- name    : QuantumOnePCA369.PauliPCA.projected_top_eigenvalue_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:21:43.994849+00:00
-- url     : https://prove2.me/theorems/8f20ee3a-9f77-56c9-a891-4c40375c3f05
-- title:
--   Lemma 4.1: $\lambda_1(\Pi\sigma\Pi)\ge\lambda\|\Pi\psi\|^2$
-- statement:
--   Let $\psi\in\mathbb C^d$, $\lambda\ge0$, $\nu\succeq0$, and let $P$ be an orthogonal projection ($P^\dagger=P$, $P^2=P$). Put $\sigma=\lambda|\psi\rangle\langle\psi|+\nu$ and $w=P\psi$. Then
--
--   1. $\lambda\,\|w\|^4\le\mathrm{Re}\,\langle w|P\sigma P|w\rangle$;
--   2. if $\mu\ge0$ dominates the Rayleigh quotient of $P\sigma P$, i.e. $\mathrm{Re}\langle u|P\sigma P|u\rangle\le\mu\|u\|^2$ for all $u$ (for instance $\mu=\lambda_1(P\sigma P)$), then
--   $$\lambda\,\|P\psi\|^2\le\mu .$$
--
--   This is the lower bound $\lambda_1(\Pi\sigma\Pi)\ge\lambda\|\Pi\psi\|^2$ from the proof of Lemma 4.1. Combined with the matching upper bound on the Rayleigh quotient, it shows that the top eigenvector of the compressed matrix $\Pi\sigma\Pi$ is close to the spike $\psi$.
--
--   **Formalization Note** Inner products are written as `star u ⬝ᵥ (M *ᵥ w)`; the top eigenvalue enters through the Rayleigh-quotient hypothesis. The assumption $\mu\ge0$ only matters when $P\psi=0$; it holds for the top eigenvalue of the positive semidefinite matrix $P\sigma P$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.1 (p. 12): "Let $|\phi\rangle$ be a top eigenvector of $\Pi\sigma\Pi$. By positivity of $\nu$, we note $\lambda_1(\Pi\sigma\Pi)\ge\lambda\|\Pi|\psi\rangle\|_2^2$." Here $\sigma=\lambda|\psi\rangle\langle\psi|+\nu$ with $\lambda>0$, $\nu\succeq0$, and $\Pi$ an orthogonal projection.

import Mathlib

open Matrix
open scoped ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem projected_top_eigenvalue_lower :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ι → ℂ) (lam μ : ℝ) (ν P : Matrix ι ι ℂ), 0 ≤ lam → ν.PosSemidef → Pᴴ = P → P * P = P → lam * ((star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ)).re) ^ 2 ≤ (star (P *ᵥ ψ) ⬝ᵥ ((P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P) *ᵥ (P *ᵥ ψ))).re ∧ ((∀ u : ι → ℂ, (star u ⬝ᵥ ((P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P) *ᵥ u)).re ≤ μ * (star u ⬝ᵥ u).re) → 0 ≤ μ → lam * (star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ)).re ≤ μ) := by sorry

end QuantumOnePCA369.PauliPCA
