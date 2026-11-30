-- Prove2me | Theorems.hex_6f.hex_c4.Thm_QuantumOnePCA369_PauliPCA_fourier_outer_convolution
-- name    : QuantumOnePCA369.PauliPCA.fourier_outer_convolution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:31:10.986165+00:00
-- url     : https://prove2.me/theorems/6fc4fa96-4967-51ce-a389-d0eafed10e82
-- title:
--   Convolution identity $\mathcal F(f*g^\dagger)(x)=\hat f(x)\hat g(x)^\dagger$ over $\mathbb F_2^n$
-- statement:
--   For a function $h$ on $\mathbb F_2^n$ with values in a complex vector space, define its Fourier transform by
--
--   $$\hat h(x)=\mathcal Fh(x)=\mathop{\mathbb E}_{y\sim\mathbb F_2^n}h(y)\,(-1)^{x\cdot y},$$
--
--   where $\mathbb E_y$ is the uniform average over the $2^n$ points of $\mathbb F_2^n$. For vector-valued $f,g:\mathbb F_2^n\to\mathbb C^k$, define the outer-product convolution $(f*g^\dagger):\mathbb F_2^n\to\mathbb C^{k\times k}$ by
--
--   $$(f*g^\dagger)(x)=\mathop{\mathbb E}_{y\sim\mathbb F_2^n}f(y)\,g(x+y)^\dagger .$$
--
--   Then for every $x\in\mathbb F_2^n$,
--
--   $$\mathcal F(f*g^\dagger)(x)=\hat f(x)\,\hat g(x)^\dagger .$$
--
--   This is the convolution identity of the Preliminaries, used to compute the structured Pauli estimators of Section 3 efficiently through Fourier transforms over $\mathbb F_2^n$.
--
--   **Formalization Note** $\mathbb F_2^n$ is `Fin n → ZMod 2`, $x\cdot y$ is the dot product in `ZMod 2`, and $(-1)^{x\cdot y}$ is `(-1 : ℂ) ^ (x ⬝ᵥ y).val`. The outer product $uw^\dagger$ is `vecMulVec u (star w)`, and both sides are written out with explicit averages.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Section 2 Preliminaries (pp. 5–6): "For $f,g:\mathbb F_2^n\to\mathbb C^k$ (or $\mathbb C^{k\times k}$), we take $\mathcal Ff(x):=\hat f(x):=\mathbb E_{y\sim\mathbb F_2^n}f(y)(-1)^{x\cdot y}$. We also make use of the outer-product convolution $(f*g^\dagger):\mathbb F_2^n\to\mathbb C^{k\times k}$, $(f*g^\dagger)(x)=\mathbb E_{y\sim\mathbb F_2^n}f(y)g(x+y)^\dagger$. In this form, the usual convolution identity may be written $\mathcal F(f*g^\dagger)(x)=\hat f(x)\hat g(x)^\dagger$."

import Mathlib

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem fourier_outer_convolution :
    ∀ {n k : ℕ} (f g : (Fin n → ZMod 2) → Fin k → ℂ) (x : Fin n → ZMod 2), (Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ z, ((-1 : ℂ) ^ (x ⬝ᵥ z).val) • ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ y, vecMulVec (f y) (star (g (z + y)))) = vecMulVec ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ y, ((-1 : ℂ) ^ (x ⬝ᵥ y).val) • f y) (star ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ w, ((-1 : ℂ) ^ (x ⬝ᵥ w).val) • g w)) := by sorry

end QuantumOnePCA369.PauliPCA
