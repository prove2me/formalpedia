-- Prove2me | Theorems.hex_7f.hex_97.Thm_QuantumOnePCA369_PauliPCA_fwht_butterfly
-- name    : QuantumOnePCA369.PauliPCA.fwht_butterfly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:17:14.031795+00:00
-- url     : https://prove2.me/theorems/7f974898-9c08-584f-9555-ea819982b5e7
-- title:
--   Fast Walsh–Hadamard butterfly: $\hat f(b,x)=\frac12(\hat f_0(x)+(-1)^b\hat f_1(x))$
-- statement:
--   Let $f:\mathbb F_2^{n+1}\to\mathbb C^k$ and write $\hat f(z)=\mathbb E_{w\sim\mathbb F_2^{n+1}}f(w)(-1)^{z\cdot w}$ for its normalized Walsh–Fourier transform. Split off the first coordinate: for $c\in\mathbb F_2$ let $f_c:\mathbb F_2^n\to\mathbb C^k$, $f_c(y)=f(c,y)$. Then for every $b\in\mathbb F_2$ and $x\in\mathbb F_2^n$,
--
--   $$\hat f(b,x)=\frac12\Big(\hat f_0(x)+(-1)^b\,\hat f_1(x)\Big).$$
--
--   This butterfly recursion is the fast Walsh–Hadamard transform. All $2^{n+1}$ values of $\hat f$ come from the $2\cdot2^n$ values of $\hat f_0,\hat f_1$ with $O(2^{n+1}k)$ additional work, giving $O(2^nnk)$ in total. This is the running-time ingredient used in Algorithm 2 (line 2) and in Lemma 3.4.
--
--   **Formalization Note** Bit strings are `Fin n → ZMod 2`, the split is `Fin.cons b x`, the $\mathbb F_2$ dot product is `⬝ᵥ`, and $2^n$ appears as `Fintype.card (Fin n → ZMod 2)`, matching `fourier_outer_convolution` and `walsh_fourier_inversion`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Algorithm 2, line 2 (p. 8): "Apply Fast Walsh-Hadamard to compute $\hat u^{(r)}_s,\hat v^{(r)}_s$, for all $r,s$", Lemma 3.4 (p. 9): "Algorithm 2 runs in $O(2^nn^2k^2R)$ time", and §1.1.1 (p. 4): "it is an easy application of the fast Walsh-Hadamard transform algorithm to compute this form for all $x$ in $O(2^n\cdot n)$ time"; Fourier transform convention $\mathcal Ff(x)=\mathbb E_{y\sim\mathbb F_2^n}f(y)(-1)^{x\cdot y}$ (§2, p. 5).

import Mathlib

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem fwht_butterfly :
    ∀ {n k : ℕ} (f : (Fin (n + 1) → ZMod 2) → Fin k → ℂ) (b : ZMod 2) (x : Fin n → ZMod 2), (Fintype.card (Fin (n + 1) → ZMod 2) : ℂ)⁻¹ • ∑ w, ((-1 : ℂ) ^ ((Fin.cons b x : Fin (n + 1) → ZMod 2) ⬝ᵥ w).val) • f w = (1 / 2 : ℂ) • ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ y, ((-1 : ℂ) ^ (x ⬝ᵥ y).val) • f (Fin.cons 0 y) + ((-1 : ℂ) ^ b.val) • ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ y, ((-1 : ℂ) ^ (x ⬝ᵥ y).val) • f (Fin.cons 1 y))) := by sorry

end QuantumOnePCA369.PauliPCA
