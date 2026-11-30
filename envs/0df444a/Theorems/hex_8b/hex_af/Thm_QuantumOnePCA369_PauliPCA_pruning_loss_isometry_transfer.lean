-- Prove2me | Theorems.hex_8b.hex_af.Thm_QuantumOnePCA369_PauliPCA_pruning_loss_isometry_transfer
-- name    : QuantumOnePCA369.PauliPCA.pruning_loss_isometry_transfer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:00:49.960151+00:00
-- url     : https://prove2.me/theorems/8baffcdc-7561-5b19-add2-9ea79b3314e1
-- title:
--   $(I-\Pi_s)\tilde\Pi_s=\tilde U_s(I-V_sV_s^\dagger)\tilde U_s^\dagger$ and the pruning loss transfer (Lemma 4.3)
-- statement:
--   Let $\tilde U\in\mathbb C^{n\times m}$ be an isometry ($\tilde U^\dagger\tilde U=I_m$), let $V\in\mathbb C^{m\times k}$ be arbitrary, and put $U=\tilde UV$, $\Pi=UU^\dagger$ and $\tilde\Pi=\tilde U\tilde U^\dagger$. Then
--
--   1. $(I-\Pi)\tilde\Pi=\tilde U\,(I-VV^\dagger)\,\tilde U^\dagger$;
--   2. for every vector $\psi\in\mathbb C^n$,
--   $$\|(I-\Pi)\tilde\Pi\,\psi\|_2^2=\|(I-VV^\dagger)\,\tilde U^\dagger\psi\|_2^2 .$$
--
--   In Algorithm 4 the candidate isometry $\tilde U_s$ is pruned to $U_s=\tilde U_sV_s$, where the columns of $V_s$ are top-$k$ eigenvectors of the estimate $\hat\rho_s$. This identity transfers the pruning loss $\|(I-\Pi_s)\tilde\Pi_s\psi_s\|^2$ in eq. (5) to the compressed space, where Lemma 4.2 (applied to $\hat\rho_s$ and the vector $\tilde U_s^\dagger\psi_s$) bounds it; this gives eq. (7).
--
--   **Formalization Note** Squared norms are written as `star w ⬝ᵥ w`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (p. 16), before eq. (7): "Moreover, $(I-\Pi_s)\tilde\Pi_s=\tilde U_s(I-V_sV_s^\dagger)\tilde U_s^\dagger$, and hence $\|(I-\Pi_s)\tilde\Pi_s|\psi_s\rangle\|_2^2\lesssim\dots$", where $\Pi_s=U_sU_s^\dagger$, $\tilde\Pi_s=\tilde U_s\tilde U_s^\dagger$ and $U_s=\tilde U_sV_s$ (Algorithm 4, line 12).

import Mathlib

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem pruning_loss_isometry_transfer :
    ∀ {n m k : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] (Ut : Matrix n m ℂ) (V : Matrix m k ℂ), Utᴴ * Ut = 1 → ∀ (ψ : n → ℂ), (1 - (Ut * V) * (Ut * V)ᴴ) * (Ut * Utᴴ) = Ut * (1 - V * Vᴴ) * Utᴴ ∧ star (((1 - (Ut * V) * (Ut * V)ᴴ) * (Ut * Utᴴ)) *ᵥ ψ) ⬝ᵥ (((1 - (Ut * V) * (Ut * V)ᴴ) * (Ut * Utᴴ)) *ᵥ ψ) = star ((1 - V * Vᴴ) *ᵥ (Utᴴ *ᵥ ψ)) ⬝ᵥ ((1 - V * Vᴴ) *ᵥ (Utᴴ *ᵥ ψ)) := by sorry

end QuantumOnePCA369.PauliPCA
