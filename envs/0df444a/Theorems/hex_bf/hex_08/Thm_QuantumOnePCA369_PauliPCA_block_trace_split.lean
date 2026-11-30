-- Prove2me | Theorems.hex_bf.hex_08.Thm_QuantumOnePCA369_PauliPCA_block_trace_split
-- name    : QuantumOnePCA369.PauliPCA.block_trace_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:02:23.68213+00:00
-- url     : https://prove2.me/theorems/bf08eb96-d2c3-4eb9-a809-bb310befd6fe
-- title:
--   $\mathrm{tr}(\rho_s)=\lambda\|\tilde U_s^\dagger\psi_s\|^2+\lambda\|(I-\tilde\Pi_s)\psi_s\|^2+\mathrm{tr}(\nu_s)$ (Lemma 4.3)
-- statement:
--   Let $\tilde U\in\mathbb C^{n\times m}$ be an isometry ($\tilde U^\dagger\tilde U=I_m$) with range projection $\tilde\Pi=\tilde U\tilde U^\dagger$, let $\psi\in\mathbb C^n$, let $\nu\in\mathbb C^{n\times n}$, and let $\lambda\in\mathbb R$. Then
--
--   $$\mathrm{tr}\big(\lambda|\psi\rangle\langle\psi|+\nu\big)=\lambda\,\|\tilde U^\dagger\psi\|_2^2+\lambda\,\|(I-\tilde\Pi)\psi\|_2^2+\mathrm{tr}(\nu),$$
--
--   where traces are real parts. Note $\|\tilde U^\dagger\psi\|_2^2=\langle\psi|\tilde U\tilde U^\dagger|\psi\rangle$.
--
--   In the proof of Lemma 4.3 this is applied to the block $\rho_s=(\langle s|\otimes I)\rho(|s\rangle\otimes I)=\lambda|\psi_s\rangle\langle\psi_s|+\nu_s$ of the state. It identifies the mass $\mathrm{tr}(|s\rangle\langle s|\otimes I\,\rho)$ with $\lambda\langle v|v\rangle+t$ for the compressed spike $v=\tilde U_s^\dagger\psi_s$ and $t=\lambda\|(I-\tilde\Pi_s)\psi_s\|^2+\mathrm{tr}(\nu_s)$, which is how Lemma 4.2 yields eq. (7).
--
--   **Formalization Note** Squared norms are written as `star w ⬝ᵥ w`; $|\psi\rangle\langle\psi|$ is `vecMulVec ψ (star ψ)`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (p. 16): "Also observe that $\mathrm{tr}(|s\rangle\langle s|\otimes I\rho)=\lambda\langle\psi_s|\tilde U_s\tilde U_s^\dagger|\psi_s\rangle+\lambda\|(I-\tilde\Pi_s)|\psi_s\rangle\|_2^2+\mathrm{tr}(|s\rangle\langle s|\otimes I\nu)$." Here $\rho=\lambda|\psi\rangle\langle\psi|+\nu$, the block of $\rho$ on the prefix $s$ is $\lambda|\psi_s\rangle\langle\psi_s|+(\langle s|\otimes I)\nu(|s\rangle\otimes I)$, and $\tilde\Pi_s=\tilde U_s\tilde U_s^\dagger$ with $\tilde U_s$ an isometry.

import Mathlib

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem block_trace_split :
    ∀ {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (Ut : Matrix n m ℂ), Utᴴ * Ut = 1 → ∀ (ψ : n → ℂ) (ν : Matrix n n ℂ) (lam : ℝ), ((lam : ℂ) • vecMulVec ψ (star ψ) + ν).trace.re = lam * (star (Utᴴ *ᵥ ψ) ⬝ᵥ (Utᴴ *ᵥ ψ)).re + lam * (star ((1 - Ut * Utᴴ) *ᵥ ψ) ⬝ᵥ ((1 - Ut * Utᴴ) *ᵥ ψ)).re + ν.trace.re := by sorry

end QuantumOnePCA369.PauliPCA
