-- Prove2me | Theorems.hex_9f.hex_91.Thm_QuantumOnePCA369_PauliPCA_clip_bias_norm
-- name    : QuantumOnePCA369.PauliPCA.clip_bias_norm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:32:05.912362+00:00
-- url     : https://prove2.me/theorems/9f91a7a7-2b4b-50a6-b747-5b8405731e9b
-- title:
--   Clipping bias: $\|\mathbb E X-\mathbb E\,\mathrm{clip}_\mu(X)\|\le\|\mathbb E X^2\|/\mu$ (proof of Lemma 3.2)
-- statement:
--   For $\mu>0$ let $\operatorname{clip}_\mu(x)=\min\{\mu,\max\{x,-\mu\}\}$, extended spectrally to Hermitian matrices. Let $X$ be a random $d\times d$ Hermitian matrix taking finitely many values $X_\omega$ with probabilities (or any nonnegative weights) $p_\omega$. Then, in the spectral norm,
--
--   $$\Bigl\|\sum_\omega p_\omega\bigl(X_\omega-\operatorname{clip}_\mu(X_\omega)\bigr)\Bigr\|\ \le\ \frac1\mu\,\Bigl\|\sum_\omega p_\omega X_\omega^2\Bigr\| ,$$
--
--   that is, $\|\mathbb EX-\mathbb E\operatorname{clip}_\mu(X)\|\le\|\mathbb EX^2\|/\mu$.
--
--   In the proof of Lemma 3.2 this is the bias term of the clipped estimator $\hat X_i$: with $\|\mathbb EX^2\|\le\beta^2$ and $\mu_i=\sqrt{M\beta_i^2/\log(4dI/\delta)}$ it is of the same order as the matrix Bernstein deviation.
--
--   **Formalization Note** The spectral extension is `cfc (clip μ) X` and the norm is the $\ell^2$ operator norm (`Matrix.Norms.L2Operator`).
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.2 (p. 7): bias of the clipped estimator, "$\|\mathbb E X_{i,m}-\mathbb E\operatorname{clip}_{\mu_i}(X_{i,m})\|_\infty\le\|\mathbb E X_{i,m}^2\|_\infty/\mu_i\le\beta^2/\mu_i$" (from $-X^2/\mu\preceq X-\operatorname{clip}_\mu(X)\preceq X^2/\mu$). Algorithm 1, line 5.

import Mathlib
import Definitions.hex_1f.hex_47.Def_QuantumOnePCA369_PauliPCA_Lepskii

open scoped Matrix.Norms.L2Operator MatrixOrder

namespace QuantumOnePCA369.PauliPCA

theorem clip_bias_norm :
    ∀ {d : ℕ} {Ω : Type} [Fintype Ω] (p : Ω → ℝ), (∀ ω, 0 ≤ p ω) → ∀ (X : Ω → Matrix (Fin d) (Fin d) ℂ), (∀ ω, (X ω).IsHermitian) → ∀ μ : ℝ, 0 < μ → ‖∑ ω, p ω • (X ω - cfc (clip μ) (X ω))‖ ≤ (1 / μ) * ‖∑ ω, p ω • (X ω * X ω)‖ := by sorry

end QuantumOnePCA369.PauliPCA
