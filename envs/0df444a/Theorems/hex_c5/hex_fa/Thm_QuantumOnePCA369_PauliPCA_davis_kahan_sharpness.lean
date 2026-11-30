-- Prove2me | Theorems.hex_c5.hex_fa.Thm_QuantumOnePCA369_PauliPCA_davis_kahan_sharpness
-- name    : QuantumOnePCA369.PauliPCA.davis_kahan_sharpness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:20:25.738222+00:00
-- url     : https://prove2.me/theorems/c5fabe64-7d9b-4488-8d5b-cade6a56a005
-- title:
--   Sharpness of Lemma 4.1: infidelity $\ge\frac{\lambda}{20\Delta}\|(I-\Pi)\psi\|^2$
-- statement:
--   The factor $\lambda/\Delta$ in the projected Davis–Kahan bound (Lemma 4.1) cannot be improved, even without estimation noise ($\xi=0$).
--
--   Let $\lambda>0$, $\Delta>0$ and $r>0$ with $4\Delta\le\lambda$ and $(\lambda-\Delta)r\le\Delta$. Then there exist a unit vector $|\psi\rangle\in\mathbb C^3$, a matrix $\nu\succeq0$ and an orthogonal projection $\Pi$ such that:
--
--   1. $\langle\psi|\nu|\psi\rangle=0$ and $\lambda-\|\nu\|_\infty\ge\Delta$, so $\sigma=\lambda|\psi\rangle\langle\psi|+\nu$ satisfies the hypotheses of Lemma 4.1;
--   2. $\|(I-\Pi)|\psi\rangle\|_2^2=r$;
--   3. every top eigenvector $|\varphi\rangle$ of $\Pi\sigma\Pi$ satisfies
--
--   $$1-\frac{|\langle\varphi|\psi\rangle|^2}{\langle\varphi|\varphi\rangle}\ \ge\ \frac{\lambda}{20\Delta}\,\|(I-\Pi)|\psi\rangle\|_2^2 .$$
--
--   Since Lemma 4.1 gives the matching upper bound $\lesssim\frac{\lambda}{\Delta}\|(I-\Pi)|\psi\rangle\|_2^2$ when $\xi=0$, the dependence on $\lambda/\Delta$ is sharp up to an absolute constant. In particular, the residual energy $\|(I-\Pi)\psi\|^2$ left by the pruning steps is amplified by $\lambda/\Delta$ in the final infidelity, which is why the analysis of Lemma 4.3 needs residuals of order $\varepsilon\Delta/\lambda$.
--
--   **Formalization Note** "Top eigenvector" means a nonzero $\varphi$ with $\Pi\sigma\Pi\varphi=m\varphi$ and $\langle x|\Pi\sigma\Pi|x\rangle\le m\langle x|x\rangle$ for all $x$. The norm is the $L^2$ operator norm. The construction uses $\psi=(\sqrt{1-r},0,\sqrt r)$, $\Pi=\mathrm{diag}(1,1,0)$ and a rank-one $\nu$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Lemma 4.1 (projected Davis–Kahan, p. 12): "for a unit vector $|\psi\rangle$, $\lambda>0$, and $\nu\succeq0$ satisfying a spectral tolerance $\langle\psi|\nu|\psi\rangle=0$, $\lambda-\|\nu\|_\infty\ge\Delta>0$. Let $\xi$ be Hermitian, $\Pi$ be any orthogonal projection, and let $|\hat\psi\rangle$ be a top eigenvector of $\hat\sigma=\Pi\sigma\Pi+\xi$ ... Then it holds that $1-|\langle\hat\psi|\psi\rangle|^2\lesssim\frac{\lambda}{\Delta}\|(I-\Pi)|\psi\rangle\|_2^2+\frac{\|\xi\|_\infty^2}{\Delta^2}$." This theorem shows the factor $\lambda/\Delta$ in front of $\|(I-\Pi)|\psi\rangle\|_2^2$ is necessary (case $\xi=0$).

import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem davis_kahan_sharpness :
    ∀ (lam Δ r : ℝ), 0 < lam → 0 < Δ → 4 * Δ ≤ lam → 0 < r → (lam - Δ) * r ≤ Δ → ∃ (ψ : Fin 3 → ℂ) (ν Pr : Matrix (Fin 3) (Fin 3) ℂ), star ψ ⬝ᵥ ψ = 1 ∧ ν.PosSemidef ∧ star ψ ⬝ᵥ (ν *ᵥ ψ) = 0 ∧ Δ ≤ lam - ‖ν‖ ∧ Prᴴ = Pr ∧ Pr * Pr = Pr ∧ (star ((1 - Pr) *ᵥ ψ) ⬝ᵥ ((1 - Pr) *ᵥ ψ)).re = r ∧ ∀ (φ : Fin 3 → ℂ) (m : ℝ), φ ≠ 0 → (Pr * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * Pr) *ᵥ φ = (m : ℂ) • φ → (∀ x : Fin 3 → ℂ, (star x ⬝ᵥ ((Pr * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * Pr) *ᵥ x)).re ≤ m * (star x ⬝ᵥ x).re) → lam / (20 * Δ) * r ≤ 1 - Complex.normSq (star φ ⬝ᵥ ψ) / (star φ ⬝ᵥ φ).re := by sorry

end QuantumOnePCA369.PauliPCA
