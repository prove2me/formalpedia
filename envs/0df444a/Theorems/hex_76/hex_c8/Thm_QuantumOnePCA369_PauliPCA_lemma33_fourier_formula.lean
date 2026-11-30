-- Prove2me | Theorems.hex_76.hex_c8.Thm_QuantumOnePCA369_PauliPCA_lemma33_fourier_formula
-- name    : QuantumOnePCA369.PauliPCA.lemma33_fourier_formula
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:51:55.98185+00:00
-- url     : https://prove2.me/theorems/76c81792-89f1-4284-970e-178b12f2a2ce
-- title:
--   Lemma 3.3: $\tilde U^\dagger\sigma_{x,Ax+c}\tilde U=i^{x\cdot(Ax+c)-x\cdot Ax}\,2^n\mathcal F^{-1}(\hat u\hat v^\dagger)(x)$
-- statement:
--   Let $A\in\mathrm{Sym}_n(\mathbb F_2)$, $c,x\in\mathbb F_2^n$ and $\tilde U\in\mathbb C^{2^n\times k}$. Let $u(y)=i^{y\cdot Ay}\tilde U^\dagger|y\rangle$ and $v(y)=i^{y\cdot Ay}(-1)^{y\cdot c}\tilde U^\dagger|y\rangle$ be the maps of Algorithm 2, line 1, with Walsh–Fourier transforms $\hat u(z)=2^{-n}\sum_y(-1)^{z\cdot y}u(y)$ and likewise $\hat v$. Then
--
--   $$\tilde U^\dagger\sigma_{x,Ax+c}\tilde U\;=\;i^{\,x\cdot(Ax+c)-x\cdot Ax}\cdot2^n\sum_{z\in\mathbb F_2^n}(-1)^{x\cdot z}\,\hat u(z)\,\hat v(z)^\dagger\;=\;i^{\,x\cdot(Ax+c)-x\cdot Ax}\cdot2^n\,\mathcal F^{-1}(\hat u\hat v^\dagger)(x).$$
--
--   This is the formula behind Lemma 3.3 (correctness of Algorithm 2), stated without the algorithm. Two fast Walsh–Hadamard transforms (lines 2–3), a pointwise product, and the phase therefore produce every projected Pauli matrix $\tilde U^\dagger\sigma_{x,Ax+c}\tilde U$, $x\in\mathbb F_2^n$, at once.
--
--   **Formalization Note** $2^n$ appears as `Fintype.card (Fin n → ZMod 2)`. $x\cdot z$ in the Fourier signs is the $\mathbb F_2$ dot product `x ⬝ᵥ z`. $y\cdot Ay$ is `quad4 A y`, and the phase uses `dot4` and `iPow` from `Def_QuantumOnePCA369_PauliPCA_Basic`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Algorithm 2 (p. 8) and proof of Lemma 3.3 (p. 9): "By linearity, $\tilde U_s^\dagger\sigma_{x,A_rx+c_r}\tilde U_s=i^{x\cdot(A_rx+c_r)-x\cdot A_rx}\cdot2^{n-\ell}(u^{(r)}_s*v^{(r)\dagger}_s)(x)=i^{x\cdot(A_rx+c_r)-x\cdot A_rx}\cdot2^{n-\ell}\mathcal F^{-1}(\hat u^{(r)}_s\hat v^{(r)\dagger}_s)(x)$. The claim follows by definition of $\pi^{(r)}_s$."

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem lemma33_fourier_formula :
    ∀ {n k : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)), A.IsSymm → ∀ (c x : Bits n) (U : Matrix (Bits n) (Fin k) ℂ), Uᴴ * pauli x (A *ᵥ x + c) * U = (iPow (dot4 x (A *ᵥ x + c) - quad4 A x) * (Fintype.card (Fin n → ZMod 2) : ℂ)) • ∑ z, ((-1 : ℂ) ^ (x ⬝ᵥ z).val) • vecMulVec ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ y, ((-1 : ℂ) ^ (z ⬝ᵥ y).val) • (iPow (quad4 A y) • (Uᴴ *ᵥ Pi.single y 1))) (star ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ w, ((-1 : ℂ) ^ (z ⬝ᵥ w).val) • ((iPow (quad4 A w) * sgn (dot2 w c)) • (Uᴴ *ᵥ Pi.single w 1)))) := by sorry

end QuantumOnePCA369.PauliPCA
