-- Prove2me | Theorems.hex_70.hex_59.Thm_QuantumOnePCA369_PauliPCA_lemma42_compressed_noise_opnorm
-- name    : QuantumOnePCA369.PauliPCA.lemma42_compressed_noise_opnorm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:21:43.386008+00:00
-- url     : https://prove2.me/theorems/7059de12-0669-575f-9673-343a4f285de8
-- title:
--   Lemma 4.2 step: $\|(I-\Pi)\nu(I-\Pi)\|_\infty\le\mathrm{tr}(\nu)/k+2\|\xi\|_\infty$
-- statement:
--   Let $\hat\sigma=\lambda|v\rangle\langle v|+\nu+\xi$ be a $d\times d$ Hermitian matrix with $\lambda\ge0$, $|v\rangle\in\mathbb C^d$, $\nu\succeq0$ and $\xi$ Hermitian. Let $1\le k<d$, and let $\Pi$ be the orthogonal projection onto a top-$k$ eigenspace of $\hat\sigma$. Then
--
--   $$\big\|(I-\Pi)\,\nu\,(I-\Pi)\big\|_\infty\ \le\ \frac{\mathrm{tr}(\nu)}{k}+2\|\xi\|_\infty .$$
--
--   This is the operator-norm bound in the second half of the proof of Lemma 4.2. The paper derives it from the Loewner inequality $(I-\Pi)\nu(I-\Pi)\preceq(I-\Pi)\hat\sigma(I-\Pi)-(I-\Pi)\xi(I-\Pi)$. Multiplied by $\mathrm{tr}(\nu)$ (via `residual_noise_opnorm_sq`), it gives $\|(I-\Pi)\nu\|_\infty^2\le\mathrm{tr}(\nu)^2/k+2\,\mathrm{tr}(\nu)\|\xi\|_\infty$, which controls the $\nu$-term in the quadratic-in-$\|\xi\|$ energy bound.
--
--   **Formalization Note** The top-$k$ projection is the platform predicate `IsTopKProj` from `Def_QuantumOnePCA369_PauliPCA_Basic`. The norm is the $L^2$ operator norm. The proof combines the platform theorems `lemma42_complement_energy`, `hermitian_rayleigh_bounds`, `hermitian_opnorm_le_of_rayleigh` and `orth_projection_compression_opnorm`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.2 (p. 14): "Note that $(I-\Pi)\nu(I-\Pi)\preceq(I-\Pi)\hat\sigma(I-\Pi)-(I-\Pi)\xi(I-\Pi)$. And hence, $\|(I-\Pi)\nu\|_\infty^2\le\mathrm{tr}(\nu)\cdot\|(I-\Pi)\nu(I-\Pi)\|_\infty\le\frac{\mathrm{tr}(\nu)^2}{k}+2\,\mathrm{tr}(\nu)\|\xi\|_\infty$" — the factor $\|(I-\Pi)\nu(I-\Pi)\|_\infty\le\mathrm{tr}(\nu)/k+2\|\xi\|_\infty$.

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem lemma42_compressed_noise_opnorm :
    ∀ {d : ℕ} (lam : ℝ) (v : Fin d → ℂ) (ν ξ P : Matrix (Fin d) (Fin d) ℂ), 0 ≤ lam → ν.PosSemidef → ξ.IsHermitian → (lam • vecMulVec v (star v) + ν + ξ).IsHermitian → ∀ (k : ℕ), 1 ≤ k → k < d → IsTopKProj (lam • vecMulVec v (star v) + ν + ξ) P k → ‖(1 - P) * ν * (1 - P)‖ ≤ ν.trace.re / k + 2 * ‖ξ‖ := by sorry

end QuantumOnePCA369.PauliPCA
