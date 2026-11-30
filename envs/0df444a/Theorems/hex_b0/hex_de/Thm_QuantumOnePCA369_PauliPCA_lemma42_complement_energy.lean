-- Prove2me | Theorems.hex_b0.hex_de.Thm_QuantumOnePCA369_PauliPCA_lemma42_complement_energy
-- name    : QuantumOnePCA369.PauliPCA.lemma42_complement_energy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:48:30.249139+00:00
-- url     : https://prove2.me/theorems/b0ded7a2-873f-5e09-97df-f88e31a14f13
-- title:
--   Lemma 4.2: $\Pi w=0\Rightarrow\langle w|\hat\sigma|w\rangle\le(\mathrm{tr}(\nu)/k+\|\xi\|)\|w\|^2$
-- statement:
--   Let $\hat\sigma=\lambda|v\rangle\langle v|+\nu+\xi$ be Hermitian, with $\lambda\in\mathbb R$, $\nu\succeq0$, and $\xi$ Hermitian satisfying $\langle x|\xi|x\rangle\le\varepsilon\|x\|^2$ for all $x$ (e.g. $\varepsilon=\|\xi\|_\infty$). Let $1\le k<d$, and let $\Pi$ be the orthogonal projection onto a top-$k$ eigenspace of $\hat\sigma$. Then every $w$ with $\Pi w=0$ satisfies
--
--   $$\langle w|\hat\sigma|w\rangle\ \le\ \Big(\frac{\mathrm{tr}(\nu)}{k}+\varepsilon\Big)\|w\|^2 .$$
--
--   This combines the spectral property of $\Pi$ with the Weyl/interlacing chain in the proof of Lemma 4.2. On the complement of the selected top-$k$ subspace, the noisy matrix $\hat\sigma$ has energy at most $\mathrm{tr}(\nu)/k+\|\xi\|_\infty$ per unit norm. Taking $w=(I-\Pi)v$ yields inequality (2).
--
--   **Formalization Note** "Top-$k$ projector" is the platform predicate `IsTopKProj`. The perturbation enters only through its quadratic-form bound. $\langle w|\hat\sigma|w\rangle$ is `(braket w (σ̂ *ᵥ w)).re` and $\|w\|^2$ is `normSq2 w`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.2 (p. 13): "Using the spectral property of $\Pi$, ... $\le(\lambda_{k+1}(\hat\sigma)+\|\xi\|_\infty)\langle v|(I-\Pi)|v\rangle$. By Weyl's inequality and rank-1 interlacing, $\lambda_{k+1}(\hat\sigma)\le\lambda_{k+1}(\sigma)+\|\xi\|_\infty\le\lambda_k(\nu)+\|\xi\|_\infty\le\frac{\mathrm{tr}(\nu)}{k}+\|\xi\|_\infty$."

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix
open scoped ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem lemma42_complement_energy :
    ∀ {d : ℕ} (lam : ℝ) (v : Fin d → ℂ) (ν ξ P : Matrix (Fin d) (Fin d) ℂ), ν.PosSemidef → ξ.IsHermitian → ∀ (ε : ℝ), (∀ x : Fin d → ℂ, (star x ⬝ᵥ (ξ *ᵥ x)).re ≤ ε * (star x ⬝ᵥ x).re) → (lam • vecMulVec v (star v) + ν + ξ).IsHermitian → ∀ (k : ℕ), 1 ≤ k → k < d → IsTopKProj (lam • vecMulVec v (star v) + ν + ξ) P k → ∀ w : Fin d → ℂ, P *ᵥ w = 0 → (braket w ((lam • vecMulVec v (star v) + ν + ξ) *ᵥ w)).re ≤ (ν.trace.re / k + ε) * normSq2 w := by sorry

end QuantumOnePCA369.PauliPCA
