-- Prove2me | Theorems.hex_8c.hex_ac.Thm_QuantumOnePCA369_PauliPCA_hermitian_courant_fischer
-- name    : QuantumOnePCA369.PauliPCA.hermitian_courant_fischer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:36:56.762517+00:00
-- url     : https://prove2.me/theorems/8cac2074-b2e5-555e-8d40-12494b051099
-- title:
--   Courant–Fischer min-max for complex Hermitian matrices: $\lambda_j=\max_{\dim V=j}\min_{x\in V}\frac{\langle x|A|x\rangle}{\|x\|^2}$
-- statement:
--   Let $A$ be an $n\times n$ complex Hermitian matrix with eigenvalues $\lambda_1(A)\ge\lambda_2(A)\ge\dots\ge\lambda_n(A)$, and let $1\le j\le n$. Then (Courant–Fischer):
--
--   1. every complex subspace $V\subseteq\mathbb C^n$ with $\dim V\ge j$ contains a nonzero vector $x$ with $\langle x|A|x\rangle\le\lambda_j(A)\,\|x\|^2$;
--   2. there is a subspace $V$ with $\dim V=j$ such that $\langle x|A|x\rangle\ge\lambda_j(A)\,\|x\|^2$ for every $x\in V$.
--
--   Equivalently,
--
--   $$\lambda_j(A)=\max_{\dim V=j}\ \min_{0\ne x\in V}\frac{\langle x|A|x\rangle}{\langle x|x\rangle}.$$
--
--   The min-max principle underlies all the spectral comparisons in Section 4: the "spectral property of $\Pi$" in Lemma 4.2, Weyl's inequality, and rank-one interlacing. The platform's existing Courant–Fischer theorem covers real matrices only; this is the complex Hermitian version that quantum states require.
--
--   **Formalization Note** `eigenvalues₀ j` is indexed from $0$ in decreasing order, so index $j$ corresponds to $\lambda_{j+1}$ and the dimension threshold is $j+1$. Quadratic forms are $\mathrm{Re}(x^\dagger Ax)$, and subspaces are `Submodule ℂ (n → ℂ)`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.2 (p. 13): "Using the spectral property of $\Pi$, $\lambda\langle v|(I-\Pi)|v\rangle^2\le\dots\le(\lambda_{k+1}(\hat\sigma)+\|\xi\|_\infty)\langle v|(I-\Pi)|v\rangle$. By Weyl's inequality and rank-1 interlacing, ..."; these spectral steps are instances of the Courant–Fischer min-max principle for Hermitian matrices (e.g. Horn–Johnson, Matrix Analysis, 2nd ed., Theorem 4.2.6).

import Mathlib

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem hermitian_courant_fischer :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian) (j : Fin (Fintype.card n)), (∀ V : Submodule ℂ (n → ℂ), (j : ℕ) + 1 ≤ Module.finrank ℂ V → ∃ x ∈ V, x ≠ 0 ∧ (star x ⬝ᵥ (A *ᵥ x)).re ≤ hA.eigenvalues₀ j * (star x ⬝ᵥ x).re) ∧ (∃ V : Submodule ℂ (n → ℂ), Module.finrank ℂ V = (j : ℕ) + 1 ∧ ∀ x ∈ V, hA.eigenvalues₀ j * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (A *ᵥ x)).re) := by sorry

end QuantumOnePCA369.PauliPCA
