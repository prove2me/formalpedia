-- Prove2me | Theorems.hex_8f.hex_cc.Thm_QuantumOnePCA369_PauliPCA_projected_pauli_frame
-- name    : QuantumOnePCA369.PauliPCA.projected_pauli_frame
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:26:55.913455+00:00
-- url     : https://prove2.me/theorems/8fcc9612-4d36-56b4-ad38-9dc6e4d2be12
-- title:
--   Projected Pauli frame: $\sum_{x,z}\mathrm{tr}(B\sigma_{x,z})L\sigma_{x,z}R=2^mLBR$
-- statement:
--   Let $m\ge0$ and let $B,L,R$ be $2^m\times2^m$ complex matrices. Then
--
--   $$\sum_{x,z\in\mathbb F_2^m}\mathrm{tr}(B\,\sigma_{x,z})\;L\,\sigma_{x,z}\,R=2^m\,L\,B\,R .$$
--
--   With $B=(\langle s|\otimes I)\rho(|s\rangle\otimes I)$ the prefix block of $\rho$ (so that $\mathrm{tr}(B\sigma_{x,z})=\mathrm{tr}(|s\rangle\langle s|\otimes\sigma_{x,z}\,\rho)$), $m=n-\ell$, and $L=R=\Pi_s$, this is the projected Pauli frame identity of Section 1.1.1:
--   $$(\langle s|\otimes\Pi_s)\rho(|s\rangle\otimes\Pi_s)=\frac1{2^{n-\ell}}\sum_{x,z}\mathrm{tr}(|s\rangle\langle s|\otimes\sigma_{x,z}\rho)\,\Pi_s\sigma_{x,z}\Pi_s .$$
--   It is the reason that signing the projected Paulis $\Pi_s\sigma_{x,z}\Pi_s$ by Pauli measurement outcomes yields unbiased estimators of the compressed blocks. Allowing different matrices $L$ and $R$ also covers the isometry form $\tilde U_s^\dagger\sigma_{x,z}\tilde U_s$ used in Lemma 3.3.
--
--   **Formalization Note** $\sigma_{x,z}$ is the platform definition `pauli x z` from `Def_QuantumOnePCA369_PauliPCA_Basic`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Section 1.1.1 Affine Pauli Sampling (p. 3): "one notes that the projected Pauli matrices $\Pi_s\sigma_{x,z}\Pi_s$ also provide a frame for the subspace along which we need estimates. $(\langle s|\otimes\Pi_s)\rho(|s\rangle\otimes\Pi_s)=\frac1{2^{n-\ell}}\sum_{x,z}\mathrm{tr}(|s\rangle\langle s|\otimes\sigma_{x,z}\rho)\,\Pi_s\sigma_{x,z}\Pi_s$."

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

namespace QuantumOnePCA369.PauliPCA

theorem projected_pauli_frame :
    ∀ {m : ℕ} (B L R : Matrix (Bits m) (Bits m) ℂ), ∑ x : Bits m, ∑ z : Bits m, (B * pauli x z).trace • (L * pauli x z * R) = ((2 : ℂ) ^ m) • (L * B * R) := by sorry

end QuantumOnePCA369.PauliPCA
