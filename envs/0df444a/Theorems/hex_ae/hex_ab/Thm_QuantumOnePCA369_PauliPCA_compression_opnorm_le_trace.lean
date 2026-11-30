-- Prove2me | Theorems.hex_ae.hex_ab.Thm_QuantumOnePCA369_PauliPCA_compression_opnorm_le_trace
-- name    : QuantumOnePCA369.PauliPCA.compression_opnorm_le_trace
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:09:55.361259+00:00
-- url     : https://prove2.me/theorems/aeab2613-959a-5a8b-9c91-80cca5d93f5c
-- title:
--   $\|V^\dagger\rho V\|_\infty\le\operatorname{tr}(\rho VV^\dagger)$ (proof of Lemma 3.6)
-- statement:
--   Let $\rho$ be a positive semidefinite $N\times N$ complex matrix and $V$ any $N\times K$ complex matrix. Then
--
--   $$\|V^\dagger\rho V\|_\infty\le\operatorname{tr}(\rho\,VV^\dagger)\qquad\text{and}\qquad\|(V^\dagger\rho V)^2\|_\infty\le\operatorname{tr}(\rho\,VV^\dagger)^2 .$$
--
--   In the proof of Lemma 3.6, $V=|s\rangle\otimes\tilde U_s$ and $V^\dagger\rho V=(\langle s|\otimes\tilde U_s^\dagger)\rho(|s\rangle\otimes\tilde U_s)=\mathbb E\hat\rho^{(r)}_s$ is the compressed state, by Lemma 3.5. Its squared norm is bounded by the squared mass $\operatorname{tr}(\rho VV^\dagger)$. Since $\tilde U_s$ is a partial isometry, $VV^\dagger\preceq|s\rangle\langle s|\otimes I$, so this mass is at most $\operatorname{tr}((|s\rangle\langle s|\otimes I)\rho)$.
--
--   **Formalization Note** The norm is the $\ell^2$ operator norm (`Matrix.Norms.L2Operator`), and traces are stated through their real parts.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.6 (p. 11): "note that by Hermiticity, $\|\mathbb E[\hat\rho^{(r)}]^2\|_\infty=\|(\langle s|\otimes\tilde U_s^\dagger)\rho(|s\rangle\otimes\tilde U_s)\|^2_\infty\le\operatorname{tr}(|s\rangle\langle s|\otimes I\rho)^2$" (uses $\|B\|_\infty\le\operatorname{tr}B$ for PSD $B$).

import Mathlib

open scoped Matrix.Norms.L2Operator ComplexOrder
open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem compression_opnorm_le_trace :
    ∀ {N K : ℕ} (ρ : Matrix (Fin N) (Fin N) ℂ), ρ.PosSemidef → ∀ (V : Matrix (Fin N) (Fin K) ℂ), ‖Vᴴ * ρ * V‖ ≤ (ρ * (V * Vᴴ)).trace.re ∧ ‖(Vᴴ * ρ * V) * (Vᴴ * ρ * V)‖ ≤ (ρ * (V * Vᴴ)).trace.re ^ 2 := by sorry

end QuantumOnePCA369.PauliPCA
