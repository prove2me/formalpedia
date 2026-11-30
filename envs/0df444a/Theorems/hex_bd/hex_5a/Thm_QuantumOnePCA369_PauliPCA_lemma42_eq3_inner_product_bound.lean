-- Prove2me | Theorems.hex_bd.hex_5a.Thm_QuantumOnePCA369_PauliPCA_lemma42_eq3_inner_product_bound
-- name    : QuantumOnePCA369.PauliPCA.lemma42_eq3_inner_product_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:31:00.022814+00:00
-- url     : https://prove2.me/theorems/bd5afb09-1eea-5c5c-8269-4997793ee1f6
-- title:
--   Lemma 4.2: inner product of (3) with $(I-\Pi)|v\rangle$
-- statement:
--   Let $\hat\sigma=\lambda|v\rangle\langle v|+\nu+\xi$ be a $d\times d$ Hermitian matrix with $\lambda\in\mathbb R$, $\nu\succeq0$ and $\xi$ Hermitian. Let $1\le k<d$, let $\Pi$ be the orthogonal projection onto a top-$k$ eigenspace of $\hat\sigma$, and put $w=(I-\Pi)|v\rangle$. Then
--
--   $$\Big(\lambda\langle v|v\rangle-\frac{\mathrm{tr}(\nu)}{k}-\|\xi\|_\infty\Big)\,\|w\|_2^2\ \le\ \big(\|(I-\Pi)\nu\|_\infty+\|\xi\|_\infty\big)\,\sqrt{\langle v|v\rangle}\;\|w\|_2 .$$
--
--   This is the inequality obtained in the proof of Lemma 4.2 by taking the inner product of equation (3) with the unit vector along $(I-\Pi)|v\rangle$; here it is multiplied through by $\|w\|_2$ so that the case $w=0$ needs no separate treatment. The first factor on the left is the paper's $\lambda\langle v|v\rangle-\mathrm{tr}(\nu)/k$, up to the $\|\xi\|_\infty$ coming from the bound $\lambda_{k+1}(\hat\sigma)\le\mathrm{tr}(\nu)/k+\|\xi\|_\infty$. Combined with `lemma42_residual_noise_sq_bound`, it yields the quadratic-in-$\|\xi\|_\infty$ estimate of Lemma 4.2.
--
--   **Formalization Note** $\|w\|_2^2$ is `(star w ⬝ᵥ w).re` and $\|w\|_2$ its square root. `IsTopKProj` is the platform's top-$k$ eigenprojection predicate and norms are $L^2$ operator norms. The proof uses the platform theorems `pruning_eq3` (equation (3)), `lemma42_complement_energy` and `hermitian_rayleigh_bounds`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.2 (p. 14): "Taking the inner product of (3) with the unit vector $\propto(I-\Pi)|v\rangle$, we observe $\lambda\langle v|v\rangle\|(I-\Pi)|v\rangle\|_2\le\lambda_{k+1}(\hat\sigma)\|(I-\Pi)|v\rangle\|_2+\|(I-\Pi)\nu\|_\infty\sqrt{\langle v|v\rangle}+\|\xi\|_\infty\sqrt{\langle v|v\rangle}\le\frac{\mathrm{tr}(\nu)}{k}\|(I-\Pi)|v\rangle\|_2+\dots$"

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem lemma42_eq3_inner_product_bound :
    ∀ {d : ℕ} (lam : ℝ) (v : Fin d → ℂ) (ν ξ P : Matrix (Fin d) (Fin d) ℂ), ν.PosSemidef → ξ.IsHermitian → (lam • vecMulVec v (star v) + ν + ξ).IsHermitian → ∀ (k : ℕ), 1 ≤ k → k < d → IsTopKProj (lam • vecMulVec v (star v) + ν + ξ) P k → (lam * (star v ⬝ᵥ v).re - ν.trace.re / k - ‖ξ‖) * (star ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v)).re ≤ (‖(1 - P) * ν‖ + ‖ξ‖) * Real.sqrt (star v ⬝ᵥ v).re * Real.sqrt (star ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v)).re := by sorry

end QuantumOnePCA369.PauliPCA
