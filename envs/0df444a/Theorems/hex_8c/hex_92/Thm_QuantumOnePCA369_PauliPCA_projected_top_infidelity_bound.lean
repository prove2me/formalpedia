-- Prove2me | Theorems.hex_8c.hex_92.Thm_QuantumOnePCA369_PauliPCA_projected_top_infidelity_bound
-- name    : QuantumOnePCA369.PauliPCA.projected_top_infidelity_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:10:16.682159+00:00
-- url     : https://prove2.me/theorems/8c929b00-676e-5009-bc1a-101ecfaeee96
-- title:
--   Lemma 4.1: $\langle\phi|\sigma|\phi\rangle\le\lambda a+\|\nu\|(1-a)$, hence $1-|\langle\phi|\psi\rangle|^2\le\frac\lambda\Delta\|(I-\Pi)\psi\|^2$
-- statement:
--   Let $\psi,\phi\in\mathbb C^d$ be unit vectors, let $\lambda\in\mathbb R$, and let $\nu\succeq0$ satisfy $\langle\psi|\nu|\psi\rangle=0$ and $\langle y|\nu|y\rangle\le N\|y\|^2$ for all $y$ (for instance $N=\|\nu\|_\infty$). Put $\sigma=\lambda|\psi\rangle\langle\psi|+\nu$ and $a=|\langle\psi|\phi\rangle|^2$. Then
--
--   1. $\mathrm{Re}\,\langle\phi|\sigma|\phi\rangle\le\lambda a+N(1-a)$;
--   2. $a\le1$;
--   3. if moreover $\lambda q\le\mathrm{Re}\,\langle\phi|\sigma|\phi\rangle$ for some $q\in\mathbb R$, and $0<\Delta\le\lambda-N$, then
--   $$\Delta\,(1-a)\le\lambda\,(1-q).$$
--
--   In the proof of Lemma 4.1, $\phi$ is a top eigenvector of $\Pi\sigma\Pi$ and $q=\|\Pi\psi\|^2$, so $\lambda q\le\lambda_1(\Pi\sigma\Pi)=\langle\phi|\sigma|\phi\rangle$ and $1-q=\|(I-\Pi)\psi\|^2$. Item 3 is then the bound $1-|\langle\phi|\psi\rangle|^2\le\frac\lambda\Delta\|(I-\Pi)\psi\|^2$: the top eigenvector of the compressed matrix is close to the spike $\psi$ whenever the projection $\Pi$ retains most of $\psi$.
--
--   **Formalization Note** Inner products are written as `star u ⬝ᵥ (M *ᵥ w)`; the operator-norm bound on $\nu$ is supplied as the quadratic-form hypothesis with constant $N$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.1 (pp. 12–13): "Let $|\phi\rangle$ be a top eigenvector of $\Pi\sigma\Pi$. By positivity of $\nu$, we note $\lambda_1(\Pi\sigma\Pi)\ge\lambda\|\Pi|\psi\rangle\|_2^2$. Also, since the support of $\nu$ is orthogonal to $|\psi\rangle$, $\lambda_1(\Pi\sigma\Pi)\le\langle\phi|\sigma|\phi\rangle\le\lambda|\langle\psi|\phi\rangle|^2+\|\nu\|_\infty(1-|\langle\phi|\psi\rangle|^2)$. Using both inequalities, we have $1-|\langle\phi|\psi\rangle|^2\le\frac\lambda\Delta\|(I-\Pi)|\psi\rangle\|_2^2$." Here $\sigma=\lambda|\psi\rangle\langle\psi|+\nu$, $\langle\psi|\nu|\psi\rangle=0$ and $\lambda-\|\nu\|_\infty\ge\Delta>0$.

import Mathlib

open Matrix
open scoped ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem projected_top_infidelity_bound :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ψ ϕ : ι → ℂ) (lam N Δ q : ℝ) (ν : Matrix ι ι ℂ), star ψ ⬝ᵥ ψ = 1 → star ϕ ⬝ᵥ ϕ = 1 → ν.PosSemidef → star ψ ⬝ᵥ (ν *ᵥ ψ) = 0 → (∀ y : ι → ℂ, (star y ⬝ᵥ (ν *ᵥ y)).re ≤ N * (star y ⬝ᵥ y).re) → (star ϕ ⬝ᵥ (((lam : ℂ) • vecMulVec ψ (star ψ) + ν) *ᵥ ϕ)).re ≤ lam * Complex.normSq (star ψ ⬝ᵥ ϕ) + N * (1 - Complex.normSq (star ψ ⬝ᵥ ϕ)) ∧ Complex.normSq (star ψ ⬝ᵥ ϕ) ≤ 1 ∧ (lam * q ≤ (star ϕ ⬝ᵥ (((lam : ℂ) • vecMulVec ψ (star ψ) + ν) *ᵥ ϕ)).re → 0 < Δ → Δ ≤ lam - N → Δ * (1 - Complex.normSq (star ψ ⬝ᵥ ϕ)) ≤ lam * (1 - q)) := by sorry

end QuantumOnePCA369.PauliPCA
