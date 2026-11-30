-- Prove2me | Theorems.hex_86.hex_f8.Thm_QuantumOnePCA369_PauliPCA_lemma42_weyl_interlacing_chain
-- name    : QuantumOnePCA369.PauliPCA.lemma42_weyl_interlacing_chain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:13:57.848498+00:00
-- url     : https://prove2.me/theorems/86f80028-33eb-5070-a312-5499786bcbb9
-- title:
--   Lemma 4.2: $\lambda_{k+1}(\hat\sigma)\le\lambda_k(\nu)+\|\xi\|\le\mathrm{tr}(\nu)/k+\|\xi\|$
-- statement:
--   Let $\sigma=\lambda|v\rangle\langle v|+\nu$ with $\lambda\in\mathbb R$, $v\in\mathbb C^d$ and $\nu\succeq0$, and let $\hat\sigma=\sigma+\xi$ with $\xi$ Hermitian. Assume $\langle x|\xi|x\rangle\le\varepsilon\|x\|^2$ for all $x$; for example $\varepsilon=\|\xi\|_\infty$. Write $\lambda_1(\cdot)\ge\lambda_2(\cdot)\ge\dots$ for eigenvalues in decreasing order. Then for every $1\le k<d$,
--
--   $$\lambda_{k+1}(\hat\sigma)\ \le\ \lambda_k(\nu)+\varepsilon\ \le\ \frac{\mathrm{tr}(\nu)}{k}+\varepsilon .$$
--
--   This is the eigenvalue chain in the proof of Lemma 4.2. The $(k+1)$-st eigenvalue of the noisy matrix $\hat\sigma$, which controls the energy of $v$ outside the top-$k$ eigenspace, is at most $\mathrm{tr}(\nu)/k+\|\xi\|_\infty$. This gives inequality (2), $\|(I-\Pi)|v\rangle\|^2\le\frac{\mathrm{tr}(\nu)}{\lambda k}+\frac{2\|\xi\|_\infty}{\lambda}$.
--
--   **Formalization Note** Mathlib's `eigenvalues₀` is indexed from $0$ in decreasing order, so `eigenvalues₀ ⟨k,_⟩` of $\hat\sigma$ is $\lambda_{k+1}(\hat\sigma)$ and `eigenvalues₀ ⟨k-1,_⟩` of $\nu$ is $\lambda_k(\nu)$. The operator-norm bound on $\xi$ enters only through its quadratic form, $\mathrm{Re}\langle x|\xi|x\rangle\le\varepsilon\|x\|^2$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Lemma 4.2 and its proof (p. 13): "Let $\sigma\in\mathbb C^{d\times d}$ be a matrix of the form $\sigma=\lambda|v\rangle\langle v|+\nu$ ... Let $\hat\sigma=\sigma+\xi$ for $\xi$ Hermitian. ... By Weyl's inequality and rank-1 interlacing, $\lambda_{k+1}(\hat\sigma)\le\lambda_{k+1}(\sigma)+\|\xi\|_\infty\le\lambda_k(\nu)+\|\xi\|_\infty\le\frac{\mathrm{tr}(\nu)}{k}+\|\xi\|_\infty$."

import Mathlib

open scoped ComplexOrder
open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem lemma42_weyl_interlacing_chain :
    ∀ {d : ℕ} (lam : ℝ) (v : Fin d → ℂ) (ν ξ : Matrix (Fin d) (Fin d) ℂ) (hν : ν.PosSemidef), ξ.IsHermitian → ∀ (ε : ℝ), (∀ x : Fin d → ℂ, (star x ⬝ᵥ (ξ *ᵥ x)).re ≤ ε * (star x ⬝ᵥ x).re) → ∀ (hσ : (lam • vecMulVec v (star v) + ν + ξ).IsHermitian) (k : ℕ) (hk1 : 1 ≤ k) (hk : k < Fintype.card (Fin d)), hσ.eigenvalues₀ ⟨k, hk⟩ ≤ hν.isHermitian.eigenvalues₀ ⟨k - 1, by omega⟩ + ε ∧ hσ.eigenvalues₀ ⟨k, hk⟩ ≤ ν.trace.re / k + ε := by sorry

end QuantumOnePCA369.PauliPCA
