-- Prove2me | Theorems.hex_a0.hex_2f.Thm_QuantumOnePCA369_PauliPCA_pauli_born_distribution
-- name    : QuantumOnePCA369.PauliPCA.pauli_born_distribution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:09:23.989751+00:00
-- url     : https://prove2.me/theorems/a02fd76d-046b-5dc2-a9d0-b7d28a15e303
-- title:
--   Product Pauli projections $\otimes_j(I+(-1)^{y_j}\sigma_j)/2$ resolve the identity; Born probabilities form a distribution
-- statement:
--   Fix a Pauli measurement setting $\theta=(\theta_1,\dots,\theta_n)$, with each $\theta_j\in\{X,Y,Z\}$ a single-qubit Pauli $\sigma_j$. For an outcome $y\in\mathbb F_2^n$ let
--
--   $$P_y=\bigotimes_{j=1}^n\frac{I+(-1)^{y_j}\sigma_j}{2}.$$
--
--   Then for every $2^n\times2^n$ complex matrix $\rho$:
--
--   1. each $P_y$ is an orthogonal projection: $P_y^\dagger=P_y$ and $P_y^2=P_y$;
--   2. the projections resolve the identity: $\sum_{y\in\mathbb F_2^n}P_y=I$;
--   3. the Born probabilities $p_\theta(y)=\mathrm{Re}\,\mathrm{tr}(\rho P_y)$ sum to $\mathrm{Re}\,\mathrm{tr}(\rho)$;
--   4. if $\rho\succeq0$, then every $p_\theta(y)\ge0$.
--
--   In particular, for a quantum state ($\rho\succeq0$, $\mathrm{tr}\rho=1$), measuring each qubit in its Pauli eigenbasis yields a probability distribution on $\mathbb F_2^n$. These are the product Pauli measurements used by Algorithm 3. The proof also establishes that single-qubit spectral projections $(I\pm\sigma)/2$ have trace $1$ (rank one).
--
--   **Formalization Note** Uses the platform definitions `PauliBasis.proj`, `tensorQ`, `PauliSetting` and `bornProb` from `Def_QuantumOnePCA369_PauliPCA_Basic`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Section 2 Preliminaries (p. 6): "Of particular interest is the family of qubit-wise unentangled measurements obtained by taking the tensor product of single-qubit Pauli eigenstates. For a Pauli $\sigma=\otimes_j\sigma_j$ with all non-identity components, the resulting rank-1 spectral projections may be written: $\bigotimes_{j=1}^n\Big(\frac{I+(-1)^{y_j}\sigma_j}{2}\Big)$, $y\in\mathbb F_2^n$."

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix
open scoped ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem pauli_born_distribution :
    ∀ {n : ℕ} (θ : PauliSetting n) (ρ : Matrix (Bits n) (Bits n) ℂ), (∀ y : Bits n, (tensorQ (fun j => (θ j).proj (y j)))ᴴ = tensorQ (fun j => (θ j).proj (y j)) ∧ tensorQ (fun j => (θ j).proj (y j)) * tensorQ (fun j => (θ j).proj (y j)) = tensorQ (fun j => (θ j).proj (y j))) ∧ ∑ y : Bits n, tensorQ (fun j => (θ j).proj (y j)) = 1 ∧ ∑ y : Bits n, bornProb ρ θ y = (ρ.trace).re ∧ (ρ.PosSemidef → ∀ y, 0 ≤ bornProb ρ θ y) := by sorry

end QuantumOnePCA369.PauliPCA
