-- Prove2me | Theorems.hex_86.hex_70.Thm_QuantumOnePCA369_PauliPCA_shifted_perturbation_norm
-- name    : QuantumOnePCA369.PauliPCA.shifted_perturbation_norm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:19:21.198474+00:00
-- url     : https://prove2.me/theorems/86706296-708b-4c77-8773-51bf5b74124b
-- title:
--   $\|\tilde U\xi\tilde U^\dagger-\|\xi\|(I-\tilde\Pi)\|_\infty\le\|\xi\|_\infty$ (proof of Lemma 4.3)
-- statement:
--   Let $\tilde U\in\mathbb C^{d\times m}$ be an isometry ($\tilde U^\dagger\tilde U=I_m$) with range projection $\tilde\Pi=\tilde U\tilde U^\dagger$, and let $\xi\in\mathbb C^{m\times m}$ be any matrix. Then the shifted lifted perturbation satisfies
--   $$\big\|\tilde U\xi\tilde U^\dagger-\|\xi\|_\infty\,(I-\tilde\Pi)\big\|_\infty\ \le\ \|\xi\|_\infty .$$
--
--   In the proof of Lemma 4.3, the compressed estimate at the zeroth layer is lifted back to the full space and shifted by $-\|\xi\|_\infty$ on the discarded subspace. This bound says that the total perturbation of $\tilde\Pi\rho\tilde\Pi$ is still at most $\|\xi\|_\infty$ in operator norm, which is what lets Lemma 4.1 be applied to the lifted matrix.
--
--   **Formalization Note** `opNorm` is the $\ell^2$ operator norm, and `IsIsometry U` means $U^\dagger U=I$. No Hermitian assumption on $\xi$ is needed.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (p. 17): "At the zeroth layer, consider the $2^n\times2^n$ matrix $\hat\rho=\tilde U_\emptyset\hat\rho_\emptyset\tilde U_\emptyset^\dagger-\|\xi_\emptyset\|_\infty(I-\tilde\Pi_\emptyset)=\tilde\Pi_\emptyset\rho\tilde\Pi_\emptyset+\tilde U_\emptyset\xi_\emptyset\tilde U_\emptyset^\dagger-\|\xi_\emptyset\|_\infty(I-\tilde\Pi_\emptyset)$. Note that by construction, $|\hat\psi\rangle=\tilde U_\emptyset|v_\emptyset\rangle$ is a top eigenvector of $\hat\rho$, and $\|\tilde U_\emptyset\xi_\emptyset\tilde U_\emptyset^\dagger-\|\xi_\emptyset\|_\infty(I-\tilde\Pi_\emptyset)\|_\infty\le\|\xi_\emptyset\|_\infty$."

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

namespace QuantumOnePCA369.PauliPCA

theorem shifted_perturbation_norm :
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (U : Matrix ι κ ℂ) (ξ : Matrix κ κ ℂ), IsIsometry U →
      opNorm (U * ξ * U.conjTranspose - ((opNorm ξ : ℝ) : ℂ) • (1 - U * U.conjTranspose)) ≤
        opNorm ξ := by sorry

end QuantumOnePCA369.PauliPCA
