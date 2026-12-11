-- Prove2me | Theorems.hex_ce.hex_26.Thm_AHU_FFT_theorem_7_2
-- name    : AHU.FFT.theorem_7_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:41.428892+00:00
-- url     : https://prove2.me/theorems/ce269fc5-868a-5528-b471-9fdd201af6aa
-- title:
--   Theorem 7.2: positive and negative wrapped convolutions via the DFT (corrected: part 2 assumes n even or ψⁿ = −1)
-- statement:
--   Let $a=[a_0,\dots,a_{n-1}]^T$ and $b=[b_0,\dots,b_{n-1}]^T$ be vectors over a commutative ring $R$, $\omega$ a principal $n$th root of unity, $\psi\in R$ with $\psi^2=\omega$, and $n$ invertible in $R$.
--
--   1. The positive wrapped convolution of $a$ and $b$ is $F^{-1}(F(a)\cdot F(b))$.
--   2. Suppose moreover that $n$ is even or $\psi^n=-1$. Let $d$ be the negative wrapped convolution of $a$ and $b$, and $\hat a=[a_0,\psi a_1,\dots,\psi^{n-1}a_{n-1}]^T$, $\hat b$, $\hat d$ likewise. Then $\hat d=F^{-1}(F(\hat a)\cdot F(\hat b))$.
--
--   When $n$ is even the extra condition is automatic: $x=\omega^{n/2}$ satisfies $x^2=1$ and $0=\sum_{j<n}\omega^{jn/2}=\frac n2(1+x)$, and $n/2$ is invertible, so $\psi^n=\omega^{n/2}=-1$.
--
--   Differences from the source:
--   - correction: part 2 under ψ² = ω, ω a principal nth root of unity, n invertible (the proof uses 'the observation that ψ^n = −1', p. 257) → part 2 additionally assumes Even n ∨ ψ ^ n = −1; reason: for odd n the observation can fail: over ℂ with n = 3, ω = e^{2πi/3}, ψ = ω² (ψ² = ω, ψ³ = 1), a = [0,1,0], b = [0,0,1] give d̂_0 = −1 but F^{−1}(F(â)·F(b̂))_0 = 1 (DISPROOF.md); F^{−1}(F(â)·F(b̂))_i = ψ^i(Σ_{j≤i} a_j b_{i−j} + ψ^n Σ_{j>i} a_j b_{n+i−j}), so part 2 holds exactly when the proof's ψ^n = −1 is available; for even n it follows from the other hypotheses, so only odd n with ψ^n ≠ −1 are excluded
--   - reading: the theorem's sentence leaves the ring and root implicit (standing assumptions of §7.1, p. 253: R commutative, ω a principal nth root of unity, n invertible in R) → binders [CommRing R], IsPrincipalRoot ω (n), IsUnit ((n : ℕ) : R); reason: standing assumptions of the section copied into the statement (trap 19); nothing beyond them is assumed
--   - encoding: column vectors [a0, …, a_{n−1}]^T over R → functions Fin n → R (indices 0, …, n−1); reason: Lean convention; same vectors
--   - encoding: 1/n and ω^{−ik} in F^{−1} (pp. 253–254) → Ring.inverse (n : R) and (Ring.inverse ω)^{ik}; reason: under the hypotheses n is a unit and ω is a unit (ω·ω^{n−1} = 1, footnote p. 253), so Ring.inverse is the genuine inverse; no instance changes
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 7.2, p. 256

import Mathlib
import Definitions.hex_17.hex_bd.Def_AHU_FFT_PrincipalRoot
import Definitions.hex_b6.hex_4d.Def_AHU_FFT_DFT
import Definitions.hex_4f.hex_2c.Def_AHU_FFT_Convolution

namespace AHU.FFT

/-- **Theorem 7.2** (Aho–Hopcroft–Ullman 1974, pp. 256–257), corrected in part 2. Let `a`, `b` be
vectors of length `n` over a commutative ring `R`, `ω` a principal `n`th root of unity, `ψ² = ω`,
and `n` invertible.
1. The positive wrapped convolution of `a` and `b` is `F⁻¹(F(a) · F(b))`.
2. Assume moreover `n` is even or `ψⁿ = −1` (the proof's observation `ψⁿ = −1`; it follows from
   the other hypotheses when `n` is even). Let `d` be the negative wrapped convolution of `a` and
   `b` and `â = [a₀, ψa₁, …, ψ^{n-1}a_{n-1}]ᵀ`, `b̂`, `d̂` likewise. Then `d̂ = F⁻¹(F(â) · F(b̂))`. -/
theorem theorem_7_2 {R : Type*} [CommRing R] (n : ℕ) (ω ψ : R) (hω : IsPrincipalRoot ω n)
    (hψ : ψ ^ 2 = ω) (hn : IsUnit (n : R)) (a b : Fin n → R) :
    posWrappedConv a b = idft ω (dft ω a * dft ω b) ∧
      (Even n ∨ ψ ^ n = -1 →
        (fun i : Fin n => ψ ^ (i : ℕ) * negWrappedConv a b i) =
          idft ω (dft ω (fun i : Fin n => ψ ^ (i : ℕ) * a i) *
            dft ω (fun i : Fin n => ψ ^ (i : ℕ) * b i))) := by sorry

end AHU.FFT
