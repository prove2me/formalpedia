-- Prove2me | Theorems.hex_8d.hex_f0.Thm_QuantumOnePCA369_PauliPCA_affine_estimator_unbiased
-- name    : QuantumOnePCA369.PauliPCA.affine_estimator_unbiased
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:21:18.205558+00:00
-- url     : https://prove2.me/theorems/8df05ce8-3e85-59d1-9634-9b52b952b75d
-- title:
--   Affine Pauli estimator is unbiased (Lemma 3.5)
-- statement:
--   Let $m,k\ge0$, let $B$ be a $2^m\times2^m$ complex matrix (indexed by $\mathbb F_2^m$), and let $U$ be a $2^m\times k$ complex matrix. For $x,z\in\mathbb F_2^m$ let $\sigma_{x,z}$ denote the $m$-qubit Pauli operator. Let $(A,c)$ range over pairs of a symmetric matrix $A\in\mathrm{Sym}_m(\mathbb F_2)$ and a vector $c\in\mathbb F_2^m$. Then
--
--   $$\sum_{(A,c)}\ \sum_{x\in\mathbb F_2^m}\operatorname{tr}\bigl(B\,\sigma_{x,Ax+c}\bigr)\,U^\dagger\sigma_{x,Ax+c}U=|\mathrm{Sym}_m(\mathbb F_2)|\,2^m\cdot U^\dagger BU .$$
--
--   Equivalently, with $(A,c)$ uniform,
--
--   $$\mathbb E_{A,c}\Bigl[\frac1{2^m}\sum_x\operatorname{tr}(B\sigma_{x,Ax+c})\,U^\dagger\sigma_{x,Ax+c}U\Bigr]=U^\dagger BU .$$
--
--   This is the deterministic core of Lemma 3.5: with $B=(\langle s|\otimes I)\rho(|s\rangle\otimes I)$, $U=\tilde U_s$ and $\operatorname{tr}(B\sigma_{x,z})$ the expected outcome $\mathbb E[\mathbf 1\{s^{(r,x,j)}=s\}O^{(r,x,j)}]$, it says that the round estimate is an unbiased estimator of the compressed block $(\langle s|\otimes\tilde U_s^\dagger)\rho(|s\rangle\otimes\tilde U_s)$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Lemma 3.5 and its proof (p. 9): "$\mathbb E[\sum_x\mathbf 1\{s^{(r,x,j)}=s\}\cdot O^{(r,x,j)}\pi^{(r)}_s(x)]=(\langle s|\otimes\tilde U_s^\dagger)\rho(|s\rangle\otimes\tilde U_s)$. Proof. For fixed $x$, $A_rx+c_r$ is uniform. Hence $\mathbb E[\sum_x\mathbf 1\{s^{(r,x,j)}=s\}\cdot O^{(r,x,j)}\sigma_{x,A_rx+c_r}]=\frac1{2^{n-\ell}}\sum_{x,z}\operatorname{tr}(|s\rangle\langle s|\otimes\sigma_{x,z}\rho)\sigma_{x,z}=(\langle s|\otimes I)\rho(|s\rangle\otimes I)$. One concludes by Lemma 3.3 and linearity."

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

namespace QuantumOnePCA369.PauliPCA

theorem affine_estimator_unbiased :
    ∀ {m k : ℕ} (B : Matrix (Bits m) (Bits m) ℂ) (U : Matrix (Bits m) (Fin k) ℂ), ∑ q : SymF2 m × Bits m, ∑ x : Bits m, (B * pauli x (q.1.1.mulVec x + q.2)).trace • (U.conjTranspose * pauli x (q.1.1.mulVec x + q.2) * U) = ((Fintype.card (SymF2 m) : ℂ) * 2 ^ m) • (U.conjTranspose * B * U) := by sorry

end QuantumOnePCA369.PauliPCA
