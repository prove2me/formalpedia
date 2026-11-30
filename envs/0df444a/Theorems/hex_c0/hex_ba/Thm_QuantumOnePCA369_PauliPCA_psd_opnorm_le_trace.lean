-- Prove2me | Theorems.hex_c0.hex_ba.Thm_QuantumOnePCA369_PauliPCA_psd_opnorm_le_trace
-- name    : QuantumOnePCA369.PauliPCA.psd_opnorm_le_trace
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:09:54.654533+00:00
-- url     : https://prove2.me/theorems/c0ba3e77-e3f3-55ee-9568-5e9bafd80f80
-- title:
--   $\|B\|_\infty\le\operatorname{tr}B$ for PSD $B$ (proof of Lemma 3.6)
-- statement:
--   For every positive semidefinite $d\times d$ complex matrix $B$, the spectral norm is at most the trace:
--
--   $$\|B\|_\infty\ \le\ \operatorname{tr}B .$$
--
--   The spectral norm of $B$ is its largest eigenvalue and the trace is the sum of all its eigenvalues, which are nonnegative. In the proof of Lemma 3.6 this bounds the norm of a compressed density matrix by its mass.
--
--   **Formalization Note** The norm is the $\ell^2$ operator norm (`Matrix.Norms.L2Operator`), and the trace is stated through its real part.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.6 (p. 11): "note that by Hermiticity, $\|\mathbb E[\hat\rho^{(r)}]^2\|_\infty=\|(\langle s|\otimes\tilde U_s^\dagger)\rho(|s\rangle\otimes\tilde U_s)\|^2_\infty\le\operatorname{tr}(|s\rangle\langle s|\otimes I\rho)^2$" (uses $\|B\|_\infty\le\operatorname{tr}B$ for PSD $B$).

import Mathlib

open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem psd_opnorm_le_trace :
    ∀ {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ), B.PosSemidef → ‖B‖ ≤ B.trace.re := by sorry

end QuantumOnePCA369.PauliPCA
