-- Prove2me | Theorems.hex_cd.hex_61.Thm_QuantumOnePCA369_PauliPCA_davis_kahan_sin_theta
-- name    : QuantumOnePCA369.PauliPCA.davis_kahan_sin_theta
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:56:26.941638+00:00
-- url     : https://prove2.me/theorems/cd613c7c-af43-5179-8449-fab1dd112337
-- title:
--   Davis–Kahan $\sin\theta$: $1-|\langle\hat\psi|\phi\rangle|^2\le4\|\xi\|^2/g^2$ (proof of Lemma 4.1)
-- statement:
--   Let $A$ be a Hermitian $d\times d$ matrix with a unit eigenvector $|\phi\rangle$, $A|\phi\rangle=\lambda_1|\phi\rangle$, which is separated from the rest of the spectrum by a gap $g>0$ in the Rayleigh sense:
--   $$\langle y|A|y\rangle\le(\lambda_1-g)\|y\|_2^2\qquad\text{for all }y\perp\phi .$$
--   Let $\xi$ be Hermitian, and let $|\hat\psi\rangle$ be a top unit eigenvector of $A+\xi$. Then
--   $$1-|\langle\hat\psi|\phi\rangle|^2\ \le\ \frac{4\,\|\xi\|_\infty^2}{g^2}.$$
--
--   This is the Davis–Kahan $\sin\theta$ step in the proof of Lemma 4.1, "By Davis–Kahan, $1-|\langle\hat\psi|\phi\rangle|^2\lesssim(\|\xi\|_\infty/(\lambda_1-\lambda_2))^2$", with the hidden constant made explicit. It is applied with $A=\Pi\sigma\Pi$, whose gap is at least $\Delta-\lambda\|(I-\Pi)\psi\|^2$.
--
--   **Formalization Note** The gap is stated through the quadratic form on $\phi^\perp$, which is equivalent to $\lambda_2(A)\le\lambda_1-g$ when $\phi$ is a top eigenvector. `IsTopEigvec` is the platform's top-eigenvector predicate and `opNorm` is the spectral norm.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.1 (p. 13): "By Davis-Kahan, $1-|\langle\hat\psi|\phi\rangle|^2\lesssim\big(\frac{\|\xi\|_\infty}{\Delta-\lambda\|(I-\Pi)|\psi\rangle\|_2^2}\big)^2$"

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

namespace QuantumOnePCA369.PauliPCA

theorem davis_kahan_sin_theta :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A ξ : Matrix ι ι ℂ) (φ ψhat : ι → ℂ) (lam1 g : ℝ),
      A.IsHermitian → ξ.IsHermitian → normSq2 φ = 1 → A.mulVec φ = (lam1 : ℂ) • φ → 0 < g →
      (∀ y : ι → ℂ, braket φ y = 0 → (braket y (A.mulVec y)).re ≤ (lam1 - g) * normSq2 y) →
      IsTopEigvec (A + ξ) ψhat →
      1 - Complex.normSq (braket ψhat φ) ≤ 4 * opNorm ξ ^ 2 / g ^ 2 := by sorry

end QuantumOnePCA369.PauliPCA
