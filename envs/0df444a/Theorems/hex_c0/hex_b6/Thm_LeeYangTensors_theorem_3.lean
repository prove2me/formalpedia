-- Prove2me | Theorems.hex_c0.hex_b6.Thm_LeeYangTensors_theorem_3
-- name    : LeeYangTensors.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:48.640103+00:00
-- url     : https://prove2.me/theorems/c0b6fe06-cbd1-52fe-81c1-97a1c4671aae
-- title:
--   Theorem 3: $LY(1)$ density matrices are closed under Pauli channels with $\min\{p_0,p_3\}\ge\max\{p_1,p_2\}$
-- statement:
--   Let $\vec p=(p_0,p_1,p_2,p_3)$ be a probability vector with
--
--   $$
--   \min\{p_0,p_3\}\ge\max\{p_1,p_2\},
--   $$
--
--   and let $\mathcal E_{\vec p}(\rho)=p_0\rho+p_1X\rho X+p_2Y\rho Y+p_3Z\rho Z$ be the single-qubit Pauli channel. If $\rho$ is an $n$-qubit density matrix with $\rho\in LY(1)$ and $\mathcal E_{\vec p}$ acts on any one qubit $i$ (and trivially on the others), then the output is again a density matrix in $LY(1)$.
--
--   Examples are the depolarizing and dephasing channels for every value of their parameter.
--
--   **Formalization Note** "Closed under" is stated as: the output is a density matrix and its $2n$-index tensor lies in $LY(1)$.
--
--   Differences from the source: none.
-- source:
--   Wong, Bravyi, Gosset, Liu, Lee-Yang tensors and Hamiltonian complexity, arXiv:2602.03605v1, Theorem 3, p. 6

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic
import Definitions.hex_71.hex_02.Def_LeeYangTensors_Qubit

namespace LeeYangTensors

theorem theorem_3 {n : ℕ} (ρ : QubitMatrix n) (hρ : IsDensity ρ) (hLY : IsLY 1 (opTensor ρ))
    (i : Fin n) (p : Fin 4 → ℝ) (hp_nonneg : ∀ k, 0 ≤ p k) (hp_sum : ∑ k, p k = 1)
    (hp : max (p 1) (p 2) ≤ min (p 0) (p 3)) :
    IsDensity (pauliChannel p i ρ) ∧ IsLY 1 (opTensor (pauliChannel p i ρ)) := by sorry

end LeeYangTensors
