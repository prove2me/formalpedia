-- Prove2me | Theorems.hex_a2.hex_c1.Thm_QuantumOnePCA369_PauliPCA_pauli_trace_orthogonality
-- name    : QuantumOnePCA369.PauliPCA.pauli_trace_orthogonality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:50:59.795613+00:00
-- url     : https://prove2.me/theorems/a2c1111b-b314-56f4-bec5-d4ef65f25345
-- title:
--   Pauli orthogonality: $\mathrm{tr}(\sigma_{x,z}\sigma_{x',z'})=2^n\,[x=x',z=z']$
-- statement:
--   For all $x,z,x',z'\in\mathbb F_2^n$,
--
--   $$\mathrm{tr}\big(\sigma_{x,z}\,\sigma_{x',z'}\big)=\begin{cases}2^n,&(x,z)=(x',z'),\\0,&\text{otherwise.}\end{cases}$$
--
--   Since every $\sigma_{x,z}$ is Hermitian, this says the $4^n$ Pauli matrices are orthogonal for the Hilbert–Schmidt inner product $\langle A,B\rangle=\mathrm{tr}(A^\dagger B)$, each of squared norm $2^n$. So $\{2^{-n/2}\sigma_{x,z}\}$ is an orthonormal basis of $\mathbb C^{2^n\times2^n}$. This orthogonality underlies the Pauli expansions $\rho=2^{-n}\sum_{x,z}\mathrm{tr}(\sigma_{x,z}\rho)\sigma_{x,z}$ used in §1.1.1 and in the proof of Lemma 3.5: the coefficients of a matrix in the Pauli basis are its traces against the Paulis.
--
--   **Formalization Note** $\sigma_{x,z}$ is `pauli x z` from `Def_QuantumOnePCA369_PauliPCA_Basic`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), §2 (p. 6) Pauli parameterization $\sigma_{x,z}:=i^{x\cdot z}\bigotimes_jX^{x_j}Z^{z_j}$; §1.1.1 (p. 3): "$(\langle s|\otimes\Pi_s)\rho(|s\rangle\otimes\Pi_s)=\frac1{2^{n-\ell}}\sum_{x,z}\mathrm{tr}(|s\rangle\langle s|\otimes\sigma_{x,z}\rho)\Pi_s\sigma_{x,z}\Pi_s$" and proof of Lemma 3.5 (p. 9): "$\frac1{2^{n-\ell}}\sum_{x,z}\mathrm{tr}(|s\rangle\langle s|\otimes\sigma_{x,z}\rho)\sigma_{x,z}=(\langle s|\otimes I)\rho(|s\rangle\otimes I)$"; these Pauli expansions rest on Hilbert–Schmidt orthogonality of the Pauli basis.

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem pauli_trace_orthogonality :
    ∀ {n : ℕ} (x z x' z' : Bits n), (pauli x z * pauli x' z').trace = if x = x' ∧ z = z' then (2 : ℂ) ^ n else 0 := by sorry

end QuantumOnePCA369.PauliPCA
