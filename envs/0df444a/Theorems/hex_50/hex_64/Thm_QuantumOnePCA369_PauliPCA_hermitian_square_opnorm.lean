-- Prove2me | Theorems.hex_50.hex_64.Thm_QuantumOnePCA369_PauliPCA_hermitian_square_opnorm
-- name    : QuantumOnePCA369.PauliPCA.hermitian_square_opnorm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:44:38.914135+00:00
-- url     : https://prove2.me/theorems/50640860-05fe-57b2-aef2-12c27579190d
-- title:
--   $\|A^2\|_\infty=\|A\|_\infty^2$ (Hermitian), $\|B^2\|_\infty\le(\mathrm{tr}B)^2$ ($B\succeq0$)
-- statement:
--   Let $A$ be a $d\times d$ complex Hermitian matrix and $B$ a $d\times d$ positive semidefinite matrix. Then, in the operator norm,
--
--   1. $\|A^2\|_\infty=\|A\|_\infty^2$;
--   2. $\|B^2\|_\infty\le(\mathrm{tr}\,B)^2$.
--
--   This is the closing step of the proof of Lemma 3.6. The mean of the block estimator, $\mathbb E[\hat\rho^{(r)}_s]=(\langle s|\otimes\tilde U_s^\dagger)\rho(|s\rangle\otimes\tilde U_s)$, is positive semidefinite. By Hermiticity its square has norm equal to the squared norm, which is at most the squared mass $\mathrm{tr}(|s\rangle\langle s|\otimes I\rho)^2$. This bounds the subtracted term in $\mathbb E[\hat\rho\hat\rho]=\mathbb E[(\hat\rho-\mathbb E\hat\rho)^2]+(\mathbb E\hat\rho)^2$.
--
--   **Formalization Note** The norm is the $L^2$ operator norm (`Matrix.Norms.L2Operator`) and the trace is its real part. Item 2 uses the platform theorem `psd_opnorm_le_trace`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.6 (p. 11): "To conclude, use a triangle inequality and note that by Hermiticity, $\|\mathbb E[\hat\rho^{(r)}]^2\|_\infty=\|(\langle s|\otimes\tilde U_s^\dagger)\rho(|s\rangle\otimes\tilde U_s)\|_\infty^2\le\mathrm{tr}(|s\rangle\langle s|\otimes I\rho)^2$."

import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem hermitian_square_opnorm :
    ∀ {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ), A.IsHermitian → B.PosSemidef → ‖A * A‖ = ‖A‖ ^ 2 ∧ ‖B * B‖ ≤ B.trace.re ^ 2 := by sorry

end QuantumOnePCA369.PauliPCA
