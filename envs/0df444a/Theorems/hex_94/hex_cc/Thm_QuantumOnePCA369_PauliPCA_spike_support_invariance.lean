-- Prove2me | Theorems.hex_94.hex_cc.Thm_QuantumOnePCA369_PauliPCA_spike_support_invariance
-- name    : QuantumOnePCA369.PauliPCA.spike_support_invariance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:57:55.676616+00:00
-- url     : https://prove2.me/theorems/94ccc248-f951-5ca1-b86b-8e9b4b042407
-- title:
--   $\nu\succeq0,\ \langle\psi|\nu|\psi\rangle=0\Rightarrow\nu\psi=0$ and $\sigma\psi=\lambda\psi$
-- statement:
--   Let $|\psi\rangle\in\mathbb C^N$ be a unit vector, $\lambda\in\mathbb C$, and let $\nu\succeq0$ satisfy $\langle\psi|\nu|\psi\rangle=0$. Put $\sigma=\lambda|\psi\rangle\langle\psi|+\nu$. Then
--
--   1. $\nu|\psi\rangle=0$, i.e. the support of $\nu$ is orthogonal to $|\psi\rangle$;
--   2. $\sigma|\psi\rangle=\lambda|\psi\rangle$, i.e. $|\psi\rangle$ is an eigenvector of the spiked matrix;
--   3. $\sigma$ preserves the orthogonal complement: if $\langle\psi|x\rangle=0$ then $\langle\psi|\sigma|x\rangle=0$.
--
--   The hypothesis of Lemma 4.1 is stated as the scalar condition $\langle\psi|\nu|\psi\rangle=0$, while its proof uses the operator statement "the support of $\nu$ is orthogonal to $|\psi\rangle$". Item 1 is the bridge between the two. Items 2–3 say that $\sigma$ splits as $\lambda$ on $\mathrm{span}\{\psi\}$ plus $\nu$ on $\psi^\perp$.
--
--   **Formalization Note** $\langle\psi|x\rangle$ is `star ψ ⬝ᵥ x`; item 1 uses Mathlib's `PosSemidef.dotProduct_mulVec_zero_iff`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.1 (p. 12): "Also, since the support of $\nu$ is orthogonal to $|\psi\rangle$, $\lambda_1(\Pi\sigma\Pi)\le\langle\phi|\sigma|\phi\rangle\le\lambda|\langle\psi|\phi\rangle|^2+\|\nu\|_\infty(1-|\langle\phi|\psi\rangle|^2)$", where the hypothesis of Lemma 4.1 is $\nu\succeq0$ with $\langle\psi|\nu|\psi\rangle=0$.

import Mathlib

open Matrix
open scoped ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem spike_support_invariance :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (ψ : n → ℂ) (lam : ℂ) (ν : Matrix n n ℂ), star ψ ⬝ᵥ ψ = 1 → ν.PosSemidef → star ψ ⬝ᵥ (ν *ᵥ ψ) = 0 → ν *ᵥ ψ = 0 ∧ (lam • vecMulVec ψ (star ψ) + ν) *ᵥ ψ = lam • ψ ∧ ∀ x : n → ℂ, star ψ ⬝ᵥ x = 0 → star ψ ⬝ᵥ ((lam • vecMulVec ψ (star ψ) + ν) *ᵥ x) = 0 := by sorry

end QuantumOnePCA369.PauliPCA
