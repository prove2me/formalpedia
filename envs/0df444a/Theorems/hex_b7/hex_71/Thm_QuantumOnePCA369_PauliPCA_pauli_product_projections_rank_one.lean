-- Prove2me | Theorems.hex_b7.hex_71.Thm_QuantumOnePCA369_PauliPCA_pauli_product_projections_rank_one
-- name    : QuantumOnePCA369.PauliPCA.pauli_product_projections_rank_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:27:08.308314+00:00
-- url     : https://prove2.me/theorems/b771068e-2f86-560a-9579-9ddcb2e97e1f
-- title:
--   Product Pauli projections $\bigotimes_j\frac{I+(-1)^{y_j}\sigma_j}{2}$ are rank-one and orthogonal
-- statement:
--   Fix a Pauli basis setting $\theta=(\theta_1,\dots,\theta_n)$ with each $\theta_j\in\{X,Y,Z\}$. For an outcome string $y\in\mathbb F_2^n$, let
--
--   $$P_y=\bigotimes_{j=1}^n\frac{I+(-1)^{y_j}\sigma_{\theta_j}}{2}$$
--
--   be the corresponding product spectral projection on $n$ qubits. Then
--
--   1. each $P_y$ has rank one: $\operatorname{tr}P_y=1$;
--   2. distinct outcomes give orthogonal projections: if $y\neq y'$ then $P_yP_{y'}=0$.
--
--   Together with `pauli_born_distribution` ($P_y$ Hermitian, idempotent, $\sum_yP_y=I$), this shows that $\{P_y\}_{y\in\mathbb F_2^n}$ is a rank-one projective measurement, the product-basis measurement used throughout the paper. Each run of the algorithm measures in such a basis and records the outcome $y$ with probability $\operatorname{tr}(\rho P_y)$.
--
--   **Formalization Note** $P_y$ is `tensorQ (fun j => (θ j).proj (y j))` from `Def_QuantumOnePCA369_PauliPCA_Basic`, where `PauliBasis.proj b y = (1/2)(1 + (-1)^y σ_b)`. Rank one is stated as trace one, which is equivalent for an orthogonal projection.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Section 2 (Preliminaries), p. 6: "Of particular interest is the family of qubit-wise unentangled measurements obtained by taking the tensor product of single-qubit Pauli eigenstates. For a Pauli $\sigma=\bigotimes_j\sigma_j$ with all non-identity components, the resulting rank-1 spectral projections may be written: $\bigotimes_{j=1}^n\big(\frac{I+(-1)^{y_j}\sigma_j}{2}\big)$, $y\in\mathbb F_2^n$."

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem pauli_product_projections_rank_one :
    ∀ {n : ℕ} (θ : PauliSetting n) (y y' : Bits n), (tensorQ (fun j => (θ j).proj (y j))).trace = 1 ∧ (y ≠ y' → tensorQ (fun j => (θ j).proj (y j)) * tensorQ (fun j => (θ j).proj (y' j)) = 0) := by sorry

end QuantumOnePCA369.PauliPCA
