-- Prove2me | Theorems.hex_77.hex_8a.Thm_QuantumOnePCA369_PauliPCA_product_basis_parity_estimator
-- name    : QuantumOnePCA369.PauliPCA.product_basis_parity_estimator
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:42:05.222326+00:00
-- url     : https://prove2.me/theorems/778a4505-825a-4d3e-bf6a-e023fd791b3a
-- title:
--   Parity of product-basis outcomes estimates $\mathrm{tr}(\rho\bigotimes_j\sigma_j)$
-- statement:
--   Fix a product Pauli measurement setting: a single-qubit Pauli $\sigma_j\in\{X,Y,Z\}$ for each qubit $j=1,\dots,n$. Let $P^{(j)}_c=\tfrac12\big(I+(-1)^c\sigma_j\big)$, $c\in\mathbb F_2$, be its spectral projections, and $P_y=\bigotimes_jP^{(j)}_{y_j}$ for $y\in\mathbb F_2^n$. Then:
--
--   1. the observable expands in the product basis as
--   $$\bigotimes_{j=1}^n\sigma_j=\sum_{y\in\mathbb F_2^n}(-1)^{y_1+\cdots+y_n}\,P_y ;$$
--   2. consequently, for every matrix $\rho$, with Born weights $p(y)=\mathrm{Re}\,\mathrm{tr}(\rho P_y)$,
--   $$\sum_{y\in\mathbb F_2^n}(-1)^{y_1+\cdots+y_n}\,p(y)=\mathrm{Re}\,\mathrm{tr}\Big(\rho\bigotimes_j\sigma_j\Big).$$
--
--   For a state $\rho$, $p$ is the outcome distribution of measuring every qubit in its Pauli basis. Part 2 then says that the parity $O=(-1)^{y_1+\cdots+y_n}\in\{\pm1\}$ of the observed bits is an unbiased estimate of the Pauli expectation $\mathrm{tr}(\sigma\rho)$. This is how Algorithm 3 turns a single qubit-wise measurement into the $\pm1$ outcome $O^{(r,x,j)}$ used in the estimator of Lemma 3.5.
--
--   **Formalization Note** `PauliBasis.obs` and `PauliBasis.proj` are the platform's single-qubit observables and projections, `tensorQ` is the $n$-fold tensor product, and `bornProb ρ θ y` is $\mathrm{Re}\,\mathrm{tr}(\rho P_y)$. `sgn c` is $(-1)^c$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), §2 Preliminaries, p. 6: "For a Pauli $\sigma=\otimes_j\sigma_j$ with all non-identity components, the resulting rank-1 spectral projections may be written: $\bigotimes_{j=1}^n\big(\frac{I+(-1)^{y_j}\sigma_j}{2}\big)$, $y\in\mathbb F_2^n$"; Algorithm 3, line 12 (p. 10): "Measure final $n-\ell$ qubits in $\sigma_{x,A_rx+c_r}$ basis; observe $O^{(r,x,j)}\in\{\pm1\}$"; proof of Lemma 3.5 (p. 9), where $\mathbb E\,O=\mathrm{tr}(\sigma\rho)$ is used.

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem product_basis_parity_estimator :
    ∀ {n : ℕ} (θ : PauliSetting n) (ρ : Matrix (Bits n) (Bits n) ℂ), tensorQ (fun j => (θ j).obs) = ∑ y : Bits n, sgn (∑ j, y j) • tensorQ (fun j => (θ j).proj (y j)) ∧ ∑ y : Bits n, (sgn (∑ j, y j)).re * bornProb ρ θ y = (Matrix.trace (ρ * tensorQ (fun j => (θ j).obs))).re := by sorry

end QuantumOnePCA369.PauliPCA
