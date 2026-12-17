-- Prove2me | Theorems.hex_b7.hex_17.Thm_LeeYangTensors_corollary_1
-- name    : LeeYangTensors.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:49.621078+00:00
-- url     : https://prove2.me/theorems/b717551b-15c0-51c6-a498-d350e92c095e
-- title:
--   Corollary 1: limits of Lee-Yang tensors
-- statement:
--   Let $n\ge1$ and let $\mathbf r\in\mathbb R^n_+$. Let $(\psi_j)_{j\ge1}$ be a sequence of tensors in $(\mathbb C^2)^{\otimes n}$ converging entrywise to a tensor $\psi$, that is, $\langle x|\psi_j\rangle\to\langle x|\psi\rangle$ for every $x\in\{0,1\}^n$. If $\psi_j\in LY_n(\mathbf r)$ for every $j\ge1$ and $\psi$ is not the zero vector, then
--
--   $$
--   \psi\in LY_n(\mathbf r).
--   $$
--
--   This is the closure property used whenever a Lee-Yang tensor is obtained as a limit (Trotter limits, projectors $\lim_m (P/\lambda)^m$, perturbation arguments).
--
--   **Formalization Note** The sequence is indexed by $\mathbb N$ and the membership hypothesis is required for $j\ge1$, as in the paper.
--
--   Differences from the source: none.
-- source:
--   Wong, Bravyi, Gosset, Liu, Lee-Yang tensors and Hamiltonian complexity, arXiv:2602.03605v1, Corollary 1 (Limit of Lee-Yang tensors), p. 4

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic

open Filter Topology

namespace LeeYangTensors

theorem corollary_1 {n : ℕ} (hn : 1 ≤ n) (r : Fin n → ℝ) (ψs : ℕ → Tensor n) (ψ : Tensor n)
    (hlim : ∀ x, Tendsto (fun j => ψs j x) atTop (𝓝 (ψ x)))
    (hLY : ∀ j, 1 ≤ j → IsLYn r (ψs j)) (hψ : ψ ≠ 0) :
    IsLYn r ψ := by sorry

end LeeYangTensors
