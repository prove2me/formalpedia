-- Prove2me | Theorems.hex_aa.hex_b2.Thm_QuantumOnePCA369_PauliPCA_prefix_parity_first_moment
-- name    : QuantumOnePCA369.PauliPCA.prefix_parity_first_moment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:47:21.835179+00:00
-- url     : https://prove2.me/theorems/aab20c84-35df-5fd9-a425-e51444592e35
-- title:
--   $\mathbb E[\mathbf 1\{s\}\,O]=\mathrm{tr}(|s\rangle\langle s|\otimes\sigma\,\rho)$ for prefix-$Z$, suffix-$\sigma$ measurement
-- statement:
--   Let $\ell\le n$, $s\in\mathbb F_2^\ell$, and let $x,z\in\mathbb F_2^n$ vanish on the first $\ell$ coordinates. Then $\sigma_{x,z}=I_{2^\ell}\otimes\sigma'$ acts only on the last $n-\ell$ qubits. Measure every qubit in a single-qubit Pauli basis $\theta_j$: the basis of $\tau_{x_j,z_j}$ on its non-identity sites, and the computational ($Z$) basis elsewhere, in particular on the $\ell$ prefix qubits. For an outcome $y\in\mathbb F_2^n$, let
--
--   $$\mathbf 1\{y_{1..\ell}=s\}\quad\text{and}\quad O(y)=(-1)^{\sum_{j:(x_j,z_j)\ne(0,0)}y_j}\in\{\pm1\}$$
--
--   be the prefix indicator and the parity outcome. Then, with Born weights $p(y)=\mathrm{Re}\,\mathrm{tr}\big(\rho\bigotimes_jP^{(\theta_j)}_{y_j}\big)$,
--
--   $$\sum_{y\in\mathbb F_2^n}\mathbf 1\{y_{1..\ell}=s\}\,O(y)\,p(y)=\mathrm{Re}\,\mathrm{tr}\big((|s\rangle\langle s|\otimes I)\,\sigma_{x,z}\,\rho\big).$$
--
--   For a quantum state this is $\mathbb E\big[\mathbf 1\{s^{(r,x,j)}=s\}\,O^{(r,x,j)}\big]=\mathrm{tr}(|s\rangle\langle s|\otimes\sigma\,\rho)$, the per-measurement identity behind the unbiasedness statement of Lemma 3.5.
--
--   **Formalization Note** $|s\rangle\langle s|\otimes I$ is the diagonal matrix with entries $\mathbf 1\{a_{1..\ell}=s\}$, and the trace is written as $\mathrm{tr}(\rho\,(|s\rangle\langle s|\otimes I)\,\sigma_{x,z})$. `bornProb ρ θ y` is $\mathrm{Re}\,\mathrm{tr}(\rho P_y)$, `sgn c` is $(-1)^c$, and `prefixBits ℓ y` is the first $\ell$ bits of $y$. The proof uses the platform theorem `pauli_eq_tensor_XYZ`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Algorithm 3, lines 11–12 (p. 10): the first $\ell$ qubits are measured in the computational basis (outcome $s^{(r,x,j)}$) and the final $n-\ell$ qubits in the $\sigma_{x,A_rx+c_r}$ basis (outcome $O^{(r,x,j)}\in\{\pm1\}$); proof of Lemma 3.5 (p. 9): "$\mathbb E\big[\sum_x\mathbf 1\{s^{(r,x,j)}=s\}\cdot O^{(r,x,j)}\sigma_{x,A_rx+c_r}\big]=\frac1{2^{n-\ell}}\sum_{x,z}\mathrm{tr}(|s\rangle\langle s|\otimes\sigma_{x,z}\rho)\sigma_{x,z}$", whose per-term identity is $\mathbb E[\mathbf 1\{s^{(r,x,j)}=s\}O^{(r,x,j)}]=\mathrm{tr}(|s\rangle\langle s|\otimes\sigma_{x,z}\,\rho)$.

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem prefix_parity_first_moment :
    ∀ {n ℓ : ℕ}, ℓ ≤ n → ∀ (x z : Bits n) (ρ : Matrix (Bits n) (Bits n) ℂ) (s : Bits ℓ), (∀ j : Fin n, j.val < ℓ → x j = 0 ∧ z j = 0) → ∑ y : Bits n, (if prefixBits ℓ y = s then (1 : ℝ) else 0) * (sgn (∑ j ∈ Finset.univ.filter (fun j => x j ≠ 0 ∨ z j ≠ 0), y j)).re * bornProb ρ (fun j => if x j = 0 then PauliBasis.Z else if z j = 0 then PauliBasis.X else PauliBasis.Y) y = (Matrix.trace (ρ * (Matrix.diagonal (fun a : Bits n => if prefixBits ℓ a = s then (1 : ℂ) else 0) * pauli x z))).re := by sorry

end QuantumOnePCA369.PauliPCA
