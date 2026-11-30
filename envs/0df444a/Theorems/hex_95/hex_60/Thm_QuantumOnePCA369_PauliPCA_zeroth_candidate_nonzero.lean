-- Prove2me | Theorems.hex_95.hex_60.Thm_QuantumOnePCA369_PauliPCA_zeroth_candidate_nonzero
-- name    : QuantumOnePCA369.PauliPCA.zeroth_candidate_nonzero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:30:53.365138+00:00
-- url     : https://prove2.me/theorems/9560ccd1-1a3d-5898-b2d3-a5c99ba7fdf6
-- title:
--   $\|(I-\tilde\Pi_\emptyset)\psi\|^2<1\Rightarrow\tilde\Pi_\emptyset\psi\ne0$ (Lemma 4.3)
-- statement:
--   Let $\tilde U\in\mathbb C^{n\times m}$ be an isometry ($\tilde U^\dagger\tilde U=I$) with $\tilde\Pi=\tilde U\tilde U^\dagger$, and let $\psi$ be a unit vector with $\|(I-\tilde\Pi)\psi\|_2^2<1$. Then
--
--   1. $\|\tilde U^\dagger\psi\|_2^2=1-\|(I-\tilde\Pi)\psi\|_2^2>0$;
--   2. $\tilde U^\dagger\psi\ne0$;
--   3. $\tilde\Pi\psi\ne0$.
--
--   At the zeroth layer of Algorithm 4, this guarantees that the compressed spike $\tilde U_\emptyset^\dagger\psi$ is nonzero, so the final eigenvector step and Lemma 4.1 are applied in the nondegenerate case.
--
--   **Formalization Note** Squared norms are written as real parts of `star w ⬝ᵥ w`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (p. 17): "Provided that $\|(I-\tilde\Pi_\emptyset)|\psi\rangle\|_2^2<1$, which will hold by our choice of parameters, it also holds that $\tilde\Pi_\emptyset|\psi\rangle\ne0$." Here $\tilde\Pi_\emptyset=\tilde U_\emptyset\tilde U_\emptyset^\dagger$ with $\tilde U_\emptyset$ an isometry and $|\psi\rangle$ a unit vector.

import Mathlib

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem zeroth_candidate_nonzero :
    ∀ {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (Ut : Matrix n m ℂ), Utᴴ * Ut = 1 → ∀ (ψ : n → ℂ), star ψ ⬝ᵥ ψ = 1 → (star ((1 - Ut * Utᴴ) *ᵥ ψ) ⬝ᵥ ((1 - Ut * Utᴴ) *ᵥ ψ)).re < 1 → (star (Utᴴ *ᵥ ψ) ⬝ᵥ (Utᴴ *ᵥ ψ)).re = 1 - (star ((1 - Ut * Utᴴ) *ᵥ ψ) ⬝ᵥ ((1 - Ut * Utᴴ) *ᵥ ψ)).re ∧ Utᴴ *ᵥ ψ ≠ 0 ∧ (Ut * Utᴴ) *ᵥ ψ ≠ 0 := by sorry

end QuantumOnePCA369.PauliPCA
