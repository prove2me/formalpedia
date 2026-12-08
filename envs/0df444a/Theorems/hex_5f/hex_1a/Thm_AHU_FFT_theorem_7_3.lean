-- Prove2me | Theorems.hex_5f.hex_1a.Thm_AHU_FFT_theorem_7_3
-- name    : AHU.FFT.theorem_7_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:55:05.473466+00:00
-- url     : https://prove2.me/theorems/5f1a1309-7ada-5d58-807e-f9e63cd5897a
-- title:
--   Theorem 7.3: Algorithm 7.1 computes the discrete Fourier transform
-- statement:
--   Let $n=2^k$, $\omega$ a principal $n$th root of unity in a commutative ring $R$, and $n$ invertible in $R$. For every input $a=[a_0,\dots,a_{n-1}]^T$, Algorithm 7.1 (Fig. 7.3) outputs $F(a)$: $b_i=\sum_{j=0}^{n-1}a_j\omega^{ji}$ for $0\le i<n$.
--
--   Differences from the source:
--   - reading: the theorem's sentence leaves the ring and root implicit (standing assumptions of §7.1, p. 253: R commutative, ω a principal nth root of unity, n invertible in R) → binders [CommRing R], IsPrincipalRoot ω (n), IsUnit ((n : ℕ) : R); reason: standing assumptions of the section copied into the statement (trap 19); nothing beyond them is assumed
--   - encoding: the program of Fig. 7.3 with arrays r_{lm} and output assignment b_{rev(l)} ← r_{l0} → fft k ω a, built from fftPass/fftTable (definition AHU.FFT.Algorithm71), with b_i = coefficient of x⁰ of r_{rev(i),0}; reason: a functional rendering of the program; rev is an involution of {0, …, 2^k − 1} and r_{l0} is a constant polynomial
--   - encoding: column vectors [a0, …, a_{n−1}]^T over R → functions Fin n → R (indices 0, …, n−1); reason: Lean convention; same vectors
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 7.3, p. 262

import Mathlib
import Definitions.hex_17.hex_bd.Def_AHU_FFT_PrincipalRoot
import Definitions.hex_b6.hex_4d.Def_AHU_FFT_DFT
import Definitions.hex_05.hex_34.Def_AHU_FFT_BitReverse
import Definitions.hex_48.hex_8a.Def_AHU_FFT_Algorithm71

namespace AHU.FFT

/-- **Theorem 7.3** (Aho–Hopcroft–Ullman 1974, p. 262). Algorithm 7.1 computes the discrete
Fourier transform: for `n = 2^k`, `ω` a principal `n`th root of unity in the commutative ring `R`
and `n` invertible in `R` (standing assumptions of §7.1, p. 253), the output
`[b₀, …, b_{n-1}]ᵀ` of Fig. 7.3 on input `a` is `F(a)`, `b_i = ∑_{j=0}^{n-1} a_j ω^{ji}`. -/
theorem theorem_7_3 {R : Type*} [CommRing R] (k : ℕ) (ω : R) (hω : IsPrincipalRoot ω (2 ^ k))
    (hn : IsUnit ((2 ^ k : ℕ) : R)) (a : Fin (2 ^ k) → R) :
    fft k ω a = dft ω a := by sorry

end AHU.FFT
