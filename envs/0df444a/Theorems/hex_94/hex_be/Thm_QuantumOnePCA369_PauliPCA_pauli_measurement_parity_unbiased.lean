-- Prove2me | Theorems.hex_94.hex_be.Thm_QuantumOnePCA369_PauliPCA_pauli_measurement_parity_unbiased
-- name    : QuantumOnePCA369.PauliPCA.pauli_measurement_parity_unbiased
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:05:41.807744+00:00
-- url     : https://prove2.me/theorems/94be72b2-45ad-556b-b7f0-2c7e75e8ded7
-- title:
--   Measuring in the $\sigma_{x,z}$ basis: $\mathbb E\,O=\mathrm{tr}(\sigma_{x,z}\rho)$
-- statement:
--   Let $x,z\in\mathbb F_2^n$ and let $\sigma_{x,z}=\bigotimes_j\tau_{x_j,z_j}$ be the corresponding Pauli matrix, with $\tau_{00}=I$, $\tau_{10}=X$, $\tau_{01}=Z$, $\tau_{11}=Y$. Measure every qubit $j$ in the single-qubit Pauli basis $\theta_j$, namely the basis of $\tau_{x_j,z_j}$ when it is not the identity, and the $Z$ basis on identity sites. Record the outcome bits $y\in\mathbb F_2^n$, and let
--
--   $$O(y)=(-1)^{\sum_{j\,:\,(x_j,z_j)\ne(0,0)}y_j}\in\{\pm1\}$$
--
--   be the parity over the non-identity sites. Then for every matrix $\rho$, with Born weights $p(y)=\mathrm{Re}\,\mathrm{tr}\big(\rho\bigotimes_jP^{(\theta_j)}_{y_j}\big)$,
--
--   $$\sum_{y\in\mathbb F_2^n}O(y)\,p(y)=\mathrm{Re}\,\mathrm{tr}\big(\rho\,\sigma_{x,z}\big).$$
--
--   For a quantum state $\rho$, this says that the $\pm1$ outcome $O$ obtained by measuring "in the $\sigma_{x,z}$ basis" has expectation $\mathrm{tr}(\sigma_{x,z}\rho)$. This is the measurement primitive of Algorithm 3 (line 12), and the identity $\mathbb E\,O=\mathrm{tr}(\sigma\rho)$ is the first step of the proof of Lemma 3.5.
--
--   **Formalization Note** `bornProb ρ θ y` is $\mathrm{Re}\,\mathrm{tr}(\rho\bigotimes_jP^{(\theta_j)}_{y_j})$ with the platform's single-qubit projections. `sgn c` is $(-1)^c$. The proof uses the platform theorem `pauli_eq_tensor_XYZ`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Algorithm 3, line 12 (p. 10): "Measure final $n-\ell$ qubits in $\sigma_{x,A_rx+c_r}$ basis; observe $O^{(r,x,j)}\in\{\pm1\}$"; proof of Lemma 3.5 (p. 9): "$\mathbb E\big[\sum_x\mathbf 1\{s^{(r,x,j)}=s\}\cdot O^{(r,x,j)}\sigma_{x,A_rx+c_r}\big]=\frac1{2^{n-\ell}}\sum_{x,z}\mathrm{tr}(|s\rangle\langle s|\otimes\sigma_{x,z}\rho)\sigma_{x,z}$"; §2 (p. 6): product spectral projections $\bigotimes_j\frac{I+(-1)^{y_j}\sigma_j}2$.

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem pauli_measurement_parity_unbiased :
    ∀ {n : ℕ} (x z : Bits n) (ρ : Matrix (Bits n) (Bits n) ℂ), ∑ y : Bits n, (sgn (∑ j ∈ Finset.univ.filter (fun j => x j ≠ 0 ∨ z j ≠ 0), y j)).re * bornProb ρ (fun j => if x j = 0 then PauliBasis.Z else if z j = 0 then PauliBasis.X else PauliBasis.Y) y = (Matrix.trace (ρ * pauli x z)).re := by sorry

end QuantumOnePCA369.PauliPCA
