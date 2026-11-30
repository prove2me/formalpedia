-- Prove2me | Theorems.hex_82.hex_a8.Thm_QuantumOnePCA369_PauliPCA_davis_kahan_noise_sharpness
-- name    : QuantumOnePCA369.PauliPCA.davis_kahan_noise_sharpness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:38:08.390172+00:00
-- url     : https://prove2.me/theorems/82a8d11e-00b2-58ee-8f18-668eefce26f4
-- title:
--   Sharpness of Lemma 4.1: noise term $\|\xi\|^2/\Delta^2$ is attained
-- statement:
--   The noise term $\|\xi\|_\infty^2/\Delta^2$ in the projected Davis–Kahan bound (Lemma 4.1) is attained up to a constant, even with $\Pi=I$.
--
--   Let $0<\Delta\le\lambda$ and $0\le e\le\Delta$. Then there exist a unit vector $|\psi\rangle\in\mathbb C^2$, a matrix $\nu\succeq0$ and a Hermitian $\xi$ such that
--
--   1. $\langle\psi|\nu|\psi\rangle=0$ and $\lambda-\|\nu\|_\infty\ge\Delta$;
--   2. $\|\xi\|_\infty\le e$;
--   3. every top eigenvector $|\varphi\rangle$ of $\hat\sigma=\lambda|\psi\rangle\langle\psi|+\nu+\xi$ satisfies
--
--   $$1-\frac{|\langle\varphi|\psi\rangle|^2}{\langle\varphi|\varphi\rangle}\ \ge\ \frac{e^2}{5\Delta^2}.$$
--
--   The example is $\psi=e_1$, $\nu=(\lambda-\Delta)e_2e_2^\dagger$ and $\xi=e(e_1e_2^\dagger+e_2e_1^\dagger)$. Together with `davis_kahan_sharpness`, which covers the residual term $\frac\lambda\Delta\|(I-\Pi)\psi\|^2$, this shows both terms of Lemma 4.1 are necessary up to absolute constants. In Lemma 4.3 this is why the zeroth-layer estimate needs $\|\xi_\emptyset\|_\infty^2\lesssim\varepsilon\Delta^2$.
--
--   **Formalization Note** "Top eigenvector" means a nonzero $\varphi$ with $\hat\sigma\varphi=m\varphi$ and $\langle x|\hat\sigma|x\rangle\le m\langle x|x\rangle$ for all $x$. The norm is the $L^2$ operator norm.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Lemma 4.1 (projected Davis–Kahan, p. 12): "$1-|\langle\hat\psi|\psi\rangle|^2\lesssim\frac{\lambda}{\Delta}\|(I-\Pi)|\psi\rangle\|_2^2+\frac{\|\xi\|_\infty^2}{\Delta^2}$", where $|\hat\psi\rangle$ is a top eigenvector of $\hat\sigma=\Pi\sigma\Pi+\xi$, $\sigma=\lambda|\psi\rangle\langle\psi|+\nu$, $\nu\succeq0$, $\langle\psi|\nu|\psi\rangle=0$, $\lambda-\|\nu\|_\infty\ge\Delta>0$. This theorem shows the noise term $\|\xi\|_\infty^2/\Delta^2$ is attained (case $\Pi=I$).

import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem davis_kahan_noise_sharpness :
    ∀ (lam Δ e : ℝ), 0 < Δ → Δ ≤ lam → 0 ≤ e → e ≤ Δ → ∃ (ψ : Fin 2 → ℂ) (ν ξ : Matrix (Fin 2) (Fin 2) ℂ), star ψ ⬝ᵥ ψ = 1 ∧ ν.PosSemidef ∧ star ψ ⬝ᵥ (ν *ᵥ ψ) = 0 ∧ Δ ≤ lam - ‖ν‖ ∧ ξ.IsHermitian ∧ ‖ξ‖ ≤ e ∧ ∀ (φ : Fin 2 → ℂ) (m : ℝ), φ ≠ 0 → ((lam : ℂ) • vecMulVec ψ (star ψ) + ν + ξ) *ᵥ φ = (m : ℂ) • φ → (∀ x : Fin 2 → ℂ, (star x ⬝ᵥ (((lam : ℂ) • vecMulVec ψ (star ψ) + ν + ξ) *ᵥ x)).re ≤ m * (star x ⬝ᵥ x).re) → e ^ 2 / (5 * Δ ^ 2) ≤ 1 - Complex.normSq (star φ ⬝ᵥ ψ) / (star φ ⬝ᵥ φ).re := by sorry

end QuantumOnePCA369.PauliPCA
