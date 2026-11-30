-- Prove2me | Theorems.hex_61.hex_8b.Thm_QuantumOnePCA369_PauliPCA_walsh_outer_parseval
-- name    : QuantumOnePCA369.PauliPCA.walsh_outer_parseval
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:17:04.321985+00:00
-- url     : https://prove2.me/theorems/618b737a-a606-5c7e-a45d-1fb21c5e8402
-- title:
--   Walsh–Plancherel: $\sum_x\hat f(x)\hat g(x)^\dagger=\mathbb E_yf(y)g(y)^\dagger$
-- statement:
--   Let $f,g:\mathbb F_2^n\to\mathbb C^k$, and let $\hat f(x)=\mathbb E_{y\sim\mathbb F_2^n}f(y)(-1)^{x\cdot y}$ be the normalized Walsh–Fourier transform of Section 2, applied entrywise. Then
--
--   $$\sum_{x\in\mathbb F_2^n}\hat f(x)\,\hat g(x)^\dagger=\mathbb E_{y\sim\mathbb F_2^n}f(y)\,g(y)^\dagger=\frac1{2^n}\sum_yf(y)\,g(y)^\dagger .$$
--
--   This is Plancherel's identity for the $\mathbb C^k$-valued transform, in the outer-product form matching the convolution identity $\mathcal F(f*g^\dagger)=\hat f\hat g^\dagger$ of the paper. Taking traces with $g=f$ gives Parseval's identity $\sum_x\|\hat f(x)\|^2=\mathbb E_y\|f(y)\|^2$. It is the energy-conservation counterpart of the Fourier tools used in Algorithm 2 (projected Pauli precomputation).
--
--   **Formalization Note** $\mathbb F_2^n$ is `Fin n → ZMod 2`, the expectation is $(\#\mathbb F_2^n)^{-1}\sum_y$, $(-1)^{x\cdot y}$ is `(-1)^(x ⬝ᵥ y).val`, and $uv^\dagger$ is `vecMulVec u (star v)`. The proof uses the platform theorem `walsh_fourier_inversion`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), §2 Preliminaries, p. 5: "We shall also make use of the Fourier transform over $\mathbb F_2^n$. For convenience, however, we will work with vector-valued maps. For $f,g:\mathbb F_2^n\to\mathbb C^k$ (or $\mathbb C^{k\times k}$), we take $\mathcal Ff(x):=\hat f(x):=\mathbb E_{y\sim\mathbb F_2^n}f(y)(-1)^{x\cdot y}$" together with the outer-product convolution $(f*g^\dagger)(x)=\mathbb E_yf(y)g(x+y)^\dagger$; Parseval/Plancherel for this normalization (O'Donnell, Analysis of Boolean Functions, Prop. 1.8 (Plancherel), adapted to vector-valued maps).

import Mathlib

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem walsh_outer_parseval :
    ∀ {n k : ℕ} (f g : (Fin n → ZMod 2) → Fin k → ℂ), ∑ x, vecMulVec ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ y, ((-1 : ℂ) ^ (x ⬝ᵥ y).val) • f y) (star ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ w, ((-1 : ℂ) ^ (x ⬝ᵥ w).val) • g w)) = (Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ y, vecMulVec (f y) (star (g y)) := by sorry

end QuantumOnePCA369.PauliPCA
