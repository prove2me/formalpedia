-- Prove2me | Theorems.hex_8c.hex_6b.Thm_QuantumOnePCA369_PauliPCA_hermitian_rayleigh_bounds
-- name    : QuantumOnePCA369.PauliPCA.hermitian_rayleigh_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:09:14.002604+00:00
-- url     : https://prove2.me/theorems/8c6bd109-05a2-541e-8c94-f9b0ef00d5a1
-- title:
--   Rayleigh–Ritz: $\lambda_N\|x\|^2\le\langle x|A|x\rangle\le\lambda_1\|x\|^2$
-- statement:
--   Let $A$ be an $N\times N$ complex Hermitian matrix with $N\ge1$ and eigenvalues $\lambda_1(A)\ge\cdots\ge\lambda_N(A)$, and let $\|A\|_\infty$ be its operator norm. Then for every vector $x\in\mathbb C^N$:
--
--   1. $\lambda_N(A)\,\|x\|^2\le\langle x|A|x\rangle$;
--   2. $\langle x|A|x\rangle\le\lambda_1(A)\,\|x\|^2$;
--   3. $|\langle x|A|x\rangle|\le\|A\|_\infty\,\|x\|^2$.
--
--   In short,
--
--   $$\lambda_N(A)\|x\|^2\le\langle x|A|x\rangle\le\lambda_1(A)\|x\|^2,\qquad|\langle x|A|x\rangle|\le\|A\|_\infty\|x\|^2 .$$
--
--   This is the Rayleigh–Ritz bound. Section 4 uses it in two places. In Lemma 4.1 it bounds $\langle\phi|\nu|\phi\rangle\le\|\nu\|_\infty\|\phi\|^2$ and the top eigenvalue of $\Pi\sigma\Pi$ by its quadratic form. In Lemma 4.2 it bounds the perturbation term $|\langle v|(I-\Pi)\xi(I-\Pi)|v\rangle|\le\|\xi\|_\infty\langle v|(I-\Pi)|v\rangle$. It also discharges the Rayleigh-domination hypotheses ("for instance $N=\|\nu\|_\infty$", "for instance $\mu=\lambda_1(P\sigma P)$") of `projected_top_infidelity_bound` and `projected_top_eigenvalue_lower`.
--
--   **Formalization Note** $\langle x|A|x\rangle$ is `star x ⬝ᵥ (A *ᵥ x)`; items 1–2 are stated for its real part, which is the whole value since $A$ is Hermitian. $\|x\|^2$ is `(star x ⬝ᵥ x).re`. `eigenvalues₀` is indexed from $0$ in decreasing order, so $\lambda_1$ and $\lambda_N$ are indices $0$ and $N-1$. The norm is the $L^2$ operator norm (`Matrix.Norms.L2Operator`).
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Section 4: proof of Lemma 4.1 (p. 12), "$\lambda_1(\Pi\sigma\Pi)\le\langle\phi|\sigma|\phi\rangle\le\lambda|\langle\psi|\phi\rangle|^2+\|\nu\|_\infty(1-|\langle\phi|\psi\rangle|^2)$", and proof of Lemma 4.2 (p. 13), "$\lambda\langle v|(I-\Pi)|v\rangle^2\le\langle v|(I-\Pi)\sigma(I-\Pi)|v\rangle=\dots\le(\lambda_{k+1}(\hat\sigma)+\|\xi\|_\infty)\langle v|(I-\Pi)|v\rangle$"; there quadratic forms are bounded by extreme eigenvalues and operator norms (Rayleigh–Ritz theorem, Horn–Johnson, Matrix Analysis, 2nd ed., Theorem 4.2.2).

import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator

namespace QuantumOnePCA369.PauliPCA

theorem hermitian_rayleigh_bounds :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian) (h0 : 0 < Fintype.card n) (x : n → ℂ), hA.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt h0 Nat.one_pos⟩ * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (A *ᵥ x)).re ∧ (star x ⬝ᵥ (A *ᵥ x)).re ≤ hA.eigenvalues₀ ⟨0, h0⟩ * (star x ⬝ᵥ x).re ∧ ‖star x ⬝ᵥ (A *ᵥ x)‖ ≤ ‖A‖ * (star x ⬝ᵥ x).re := by sorry

end QuantumOnePCA369.PauliPCA
