-- Prove2me | Theorems.hex_8a.hex_cd.Thm_QuantumOnePCA369_PauliPCA_isometry_conj_opnorm
-- name    : QuantumOnePCA369.PauliPCA.isometry_conj_opnorm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:42:55.838107+00:00
-- url     : https://prove2.me/theorems/8acd2175-bd81-56ad-a796-041770676a3c
-- title:
--   Isometric lift preserves norm: $\|U\xi U^\dagger\|_\infty=\|\xi\|_\infty$
-- statement:
--   Let $U$ be an $N\times K$ complex matrix with orthonormal columns, $U^\dagger U=I_K$ (an isometry, $K\ge1$), and let $\xi$ be any $K\times K$ complex matrix. Then, in the operator norm,
--
--   1. $\|U\|_\infty=1$;
--   2. $\|U\xi U^\dagger\|_\infty=\|\xi\|_\infty$.
--
--   In the algorithm, $U=\tilde U_s$ is the isometry whose columns span the current low-dimensional subspace $\tilde\Pi_s=\tilde U_s\tilde U_s^\dagger$. The block estimate $\hat\rho_s$ is learned in these coordinates, and its error $\xi_s$ is lifted back to the full space as $\tilde U_s\xi_s\tilde U_s^\dagger$. Item 2 says that this lift does not change the size of the error, which the zeroth-layer step of Lemma 4.3 uses to apply Lemma 4.1 with perturbation norm $\|\xi_\emptyset\|_\infty$.
--
--   **Formalization Note** The norm is Mathlib's $L^2$ operator norm on (rectangular) matrices (`Matrix.Norms.L2Operator`). The isometry condition is `Uᴴ * U = 1`, and nonemptiness of the column index stands for $K\ge1$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (p. 17): "At the zeroth layer, consider the $2^n\times2^n$ matrix $\hat\rho=\tilde U_\emptyset\hat\rho_\emptyset\tilde U_\emptyset^\dagger-\|\xi_\emptyset\|_\infty(I-\tilde\Pi_\emptyset)=\tilde\Pi_\emptyset\rho\tilde\Pi_\emptyset+\tilde U_\emptyset\xi_\emptyset\tilde U_\emptyset^\dagger-\|\xi_\emptyset\|_\infty(I-\tilde\Pi_\emptyset)$ ... $\|\tilde U_\emptyset\xi_\emptyset\tilde U_\emptyset^\dagger-\|\xi_\emptyset\|_\infty(I-\tilde\Pi_\emptyset)\|_\infty\le\|\xi_\emptyset\|_\infty$", where conjugating the small perturbation $\xi_\emptyset$ by the isometry $\tilde U_\emptyset$ preserves its operator norm.

import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator

namespace QuantumOnePCA369.PauliPCA

theorem isometry_conj_opnorm :
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty κ] (U : Matrix ι κ ℂ) (ξ : Matrix κ κ ℂ), Uᴴ * U = 1 → ‖U‖ = 1 ∧ ‖U * ξ * Uᴴ‖ = ‖ξ‖ := by sorry

end QuantumOnePCA369.PauliPCA
