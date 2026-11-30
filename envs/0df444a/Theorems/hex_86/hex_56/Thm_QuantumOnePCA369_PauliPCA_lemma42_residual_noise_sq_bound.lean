-- Prove2me | Theorems.hex_86.hex_56.Thm_QuantumOnePCA369_PauliPCA_lemma42_residual_noise_sq_bound
-- name    : QuantumOnePCA369.PauliPCA.lemma42_residual_noise_sq_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:25:18.612719+00:00
-- url     : https://prove2.me/theorems/8656604d-d810-54e9-82cf-35844fef8a8d
-- title:
--   Lemma 4.2: $\|(I-\Pi)\nu\|_\infty^2\le\mathrm{tr}(\nu)^2/k+2\,\mathrm{tr}(\nu)\|\xi\|_\infty$
-- statement:
--   Let $\hat\sigma=\lambda|v\rangle\langle v|+\nu+\xi$ be a $d\times d$ Hermitian matrix with $\lambda\ge0$, $\nu\succeq0$ and $\xi$ Hermitian. Let $1\le k<d$, and let $\Pi$ be the orthogonal projection onto a top-$k$ eigenspace of $\hat\sigma$. Then
--
--   $$\|(I-\Pi)\nu\|_\infty^2\ \le\ \frac{\mathrm{tr}(\nu)^2}{k}+2\,\mathrm{tr}(\nu)\,\|\xi\|_\infty .$$
--
--   This is the full displayed chain in the second half of the proof of Lemma 4.2. Taking the inner product of equation (3) with the unit vector along $(I-\Pi)|v\rangle$ produces the term $\|(I-\Pi)\nu\|_\infty\sqrt{\langle v|v\rangle}$, and this bound controls it. The result is the quadratic-in-$\|\xi\|_\infty$ estimate $\|(I-\Pi)|v\rangle\|_2^2\lesssim\frac{t}{\lambda k}+\frac{k\|\xi\|_\infty^2}{\lambda(\lambda\langle v|v\rangle+t)}$.
--
--   **Formalization Note** `IsTopKProj` is the platform's top-$k$ eigenprojection predicate. The norm is the $L^2$ operator norm and the trace is its real part. The proof chains the platform theorems `residual_noise_opnorm_sq` and `lemma42_compressed_noise_opnorm`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.2 (p. 14): "And hence, $\|(I-\Pi)\nu\|_\infty^2\le\mathrm{tr}(\nu)\cdot\|(I-\Pi)\nu(I-\Pi)\|_\infty\le\frac{\mathrm{tr}(\nu)^2}{k}+2\,\mathrm{tr}(\nu)\|\xi\|_\infty$."

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem lemma42_residual_noise_sq_bound :
    ∀ {d : ℕ} (lam : ℝ) (v : Fin d → ℂ) (ν ξ P : Matrix (Fin d) (Fin d) ℂ), 0 ≤ lam → ν.PosSemidef → ξ.IsHermitian → (lam • vecMulVec v (star v) + ν + ξ).IsHermitian → ∀ (k : ℕ), 1 ≤ k → k < d → IsTopKProj (lam • vecMulVec v (star v) + ν + ξ) P k → ‖(1 - P) * ν‖ ^ 2 ≤ ν.trace.re ^ 2 / k + 2 * ν.trace.re * ‖ξ‖ := by sorry

end QuantumOnePCA369.PauliPCA
