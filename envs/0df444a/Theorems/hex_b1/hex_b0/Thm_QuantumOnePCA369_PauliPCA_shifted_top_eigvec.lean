-- Prove2me | Theorems.hex_b1.hex_b0.Thm_QuantumOnePCA369_PauliPCA_shifted_top_eigvec
-- name    : QuantumOnePCA369.PauliPCA.shifted_top_eigvec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:19:07.251195+00:00
-- url     : https://prove2.me/theorems/b1b0c863-503d-58c3-a204-b6987c88d16c
-- title:
--   Lifted top eigenvector $\tilde Uv$ of $\tilde\Pi\rho\tilde\Pi+\tilde U\xi\tilde U^\dagger-\|\xi\|(I-\tilde\Pi)$ (proof of Lemma 4.3)
-- statement:
--   Let $\tilde U\in\mathbb C^{d\times m}$ be an isometry ($\tilde U^\dagger\tilde U=I_m$) with $\tilde\Pi=\tilde U\tilde U^\dagger$, let $\rho\succeq0$ be a $d\times d$ positive semidefinite matrix, and let $\xi$ be an $m\times m$ matrix. Suppose $v$ is a top unit eigenvector of the compressed estimate
--   $$\hat\rho_\emptyset=\tilde U^\dagger\rho\tilde U+\xi .$$
--   That is, $\hat\rho_\emptyset v=\mu v$ for a real $\mu$ that is at least the real part of every eigenvalue. Then $\tilde Uv$ is a top unit eigenvector of the lifted and shifted matrix
--   $$\hat\rho=\tilde\Pi\rho\tilde\Pi+\tilde U\xi\tilde U^\dagger-\|\xi\|_\infty(I-\tilde\Pi),$$
--   with the same eigenvalue $\mu$.
--
--   This is the step "by construction, $|\hat\psi\rangle=\tilde U_\emptyset|v_\emptyset\rangle$ is a top eigenvector of $\hat\rho$" in the proof of Lemma 4.3. The shift by $-\|\xi\|_\infty$ ensures that the discarded subspace cannot carry a larger eigenvalue than the compressed top eigenvalue.
--
--   **Formalization Note** "Top eigenvector" is the platform predicate `IsTopEigvec`. The theorem uses $\tilde U\tilde U^\dagger\rho\,\tilde U\tilde U^\dagger$ for $\tilde\Pi\rho\tilde\Pi$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (p. 17): "At the zeroth layer, consider the $2^n\times2^n$ matrix $\hat\rho=\tilde U_\emptyset\hat\rho_\emptyset\tilde U_\emptyset^\dagger-\|\xi_\emptyset\|_\infty(I-\tilde\Pi_\emptyset)=\tilde\Pi_\emptyset\rho\tilde\Pi_\emptyset+\tilde U_\emptyset\xi_\emptyset\tilde U_\emptyset^\dagger-\|\xi_\emptyset\|_\infty(I-\tilde\Pi_\emptyset)$. Note that by construction, $|\hat\psi\rangle=\tilde U_\emptyset|v_\emptyset\rangle$ is a top eigenvector of $\hat\rho$, and $\|\tilde U_\emptyset\xi_\emptyset\tilde U_\emptyset^\dagger-\|\xi_\emptyset\|_\infty(I-\tilde\Pi_\emptyset)\|_\infty\le\|\xi_\emptyset\|_\infty$."

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open scoped ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem shifted_top_eigvec :
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (U : Matrix ι κ ℂ) (ρ : Matrix ι ι ℂ) (ξ : Matrix κ κ ℂ) (v : κ → ℂ),
      IsIsometry U → ρ.PosSemidef →
      IsTopEigvec (U.conjTranspose * ρ * U + ξ) v →
      IsTopEigvec ((U * U.conjTranspose) * ρ * (U * U.conjTranspose) + U * ξ * U.conjTranspose
          - ((opNorm ξ : ℝ) : ℂ) • (1 - U * U.conjTranspose)) (U.mulVec v) := by sorry

end QuantumOnePCA369.PauliPCA
