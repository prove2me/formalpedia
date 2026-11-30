-- Prove2me | Theorems.hex_73.hex_45.Thm_QuantumOnePCA369_PauliPCA_projected_davis_kahan_exact
-- name    : QuantumOnePCA369.PauliPCA.projected_davis_kahan_exact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:23:25.615273+00:00
-- url     : https://prove2.me/theorems/7345e168-18cf-5b40-9bee-d9c1b16dd3b4
-- title:
--   Projected Davis–Kahan, noise-free case with constant $1$
-- statement:
--   Let $\sigma\in\mathbb C^{d\times d}$ be of the form
--
--   $$\sigma=\lambda|\psi\rangle\langle\psi|+\nu,$$
--
--   where $|\psi\rangle$ is a unit vector, $\lambda>0$, and $\nu\succeq0$ satisfies the spectral tolerance $\langle\psi|\nu|\psi\rangle=0$ and $\lambda-\|\nu\|_\infty\ge\Delta>0$. Let $\Pi$ be an orthogonal projection and let $|\phi\rangle$ be a top unit eigenvector of $\Pi\sigma\Pi$. Then
--
--   $$1-|\langle\phi|\psi\rangle|^2\;\le\;\frac{\lambda}{\Delta}\,\big\|(I-\Pi)|\psi\rangle\big\|_2^2 .$$
--
--   This is the noise-free case $\xi=0$ of Lemma 4.1 (projected Davis–Kahan), with the absolute constant equal to $1$ instead of an unspecified constant. It quantifies how much fidelity with $|\psi\rangle$ is lost when the top eigenvector is computed inside a subspace that misses part of $|\psi\rangle$: the loss is the missed mass, amplified by at most the inverse relative gap $\lambda/\Delta$. In Algorithm 4 this governs the last layer: if the kept subspace $\tilde U_\emptyset$ retains mass $m$ of $|\psi\rangle$, the exact top eigenvector has fidelity at least $1-\lambda(1-m)/\Delta$.
--
--   **Formalization Note** A top eigenvector is a unit vector $v$ with $Av=\mu v$ for a real $\mu$ dominating the real parts of all eigenvalues of $A$ (`IsTopEigvec`); $\|\cdot\|_\infty$ is the $\ell^2$ operator norm (`opNorm`), and $|\langle\phi|\psi\rangle|^2$ is `Complex.normSq (braket ψhat ψ)`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Lemma 4.1 (p. 12) and the first display chain of its proof (pp. 12–13): $\lambda_1(\Pi\sigma\Pi)\ge\lambda\|\Pi|\psi\rangle\|_2^2$ and $\lambda_1(\Pi\sigma\Pi)\le\lambda|\langle\psi|\phi\rangle|^2+\|\nu\|_\infty(1-|\langle\phi|\psi\rangle|^2)$

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open scoped ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem projected_davis_kahan_exact :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ψ ψhat : ι → ℂ) (lam Δ : ℝ)
      (ν Pj : Matrix ι ι ℂ),
      normSq2 ψ = 1 → 0 < lam → ν.PosSemidef → braket ψ (ν.mulVec ψ) = 0 →
      0 < Δ → Δ ≤ lam - opNorm ν → IsOrthProj Pj →
      IsTopEigvec (Pj * ((lam : ℂ) • Matrix.vecMulVec ψ (star ψ) + ν) * Pj) ψhat →
      1 - Complex.normSq (braket ψhat ψ) ≤ lam / Δ * normSq2 ((1 - Pj).mulVec ψ) := by sorry

end QuantumOnePCA369.PauliPCA
