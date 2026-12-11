-- Prove2me | Theorems.hex_b7.hex_17.Thm_AHU_FFT_lemma_7_2
-- name    : AHU.FFT.lemma_7_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:49.738677+00:00
-- url     : https://prove2.me/theorems/b717939e-4a11-5e21-bdb8-944b5881492d
-- title:
--   Lemma 7.2: q_{lm} = x^{2^m} − ω^{rev(l/2^m)}
-- statement:
--   Let $n=2^k$, let $\omega$ be a principal $n$th root of unity in a commutative ring $R$ in which $n$ is invertible. For $0\le j<2^k$ let $\mathrm{rev}(j)$ be the $k$-bit reversal of $j$ and $c_j=\omega^{\mathrm{rev}(j)}$. For $0\le m\le k$ and $l$ an integer multiple of $2^m$ with $0\le l\le 2^k-1$, let $q_{lm}=\prod_{j=l}^{l+2^m-1}(x-c_j)\in R[x]$. Then $q_{lm}=x^{2^m}-\omega^{\mathrm{rev}(l/2^m)}$.
--
--   Differences from the source:
--   - reading: Lemma 7.2 states no invertibility of n; §7.1 assumes throughout that n has a multiplicative inverse in R (p. 253) → hypothesis IsUnit ((2^k : ℕ) : R); reason: standing assumption of §7.1 carried into §7.2; the proof uses ω^{n/2} = −1 (p. 260), which needs it: in R = 𝔽₂[t]/(t³), ω = 1 + t is a principal 4th root (ω ≠ 1, ω⁴ = 1, (1+ω)(1+ω²) = t³ = 0) but q_{01} = (x − 1)(x − ω²) = x² + t²x + (1 + t²) ≠ x² − 1 = x² + 1
--   - reading: ranges of l and m given where q_{lm} is defined (p. 258): 0 ≤ m ≤ k, l an integer multiple of 2^m in 0 ≤ l ≤ 2^k − 1 → hypotheses m ≤ k, l < 2^k, 2^m ∣ l; reason: the lemma's statement uses q_{lm} as defined on p. 258
--   - encoding: c_j = ω^{rev(j)}, the product Π_{j=l}^{l+2^m−1}(x − c_j) → ∏ j ∈ Finset.Ico l (l + 2^m), (X − C (ω ^ bitRev k j)) in R[X]; reason: Lean convention; same polynomial
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 7.2, p. 259

import Mathlib
import Definitions.hex_17.hex_bd.Def_AHU_FFT_PrincipalRoot
import Definitions.hex_05.hex_34.Def_AHU_FFT_BitReverse

namespace AHU.FFT

open Polynomial

/-- **Lemma 7.2** (Aho–Hopcroft–Ullman 1974, p. 259). Let `n = 2^k` and let `ω` be a principal
`n`th root of unity in the commutative ring `R`, `n` invertible in `R` (standing assumption of
§7.1, p. 253). For `0 ≤ j < 2^k` let `rev(j)` be the `k`-bit reversal of `j`, `c_j = ω^{rev(j)}`,
and for `0 ≤ m ≤ k` and `l` an integer multiple of `2^m` with `0 ≤ l ≤ 2^k − 1` (p. 258) let
`q_{lm} = ∏_{j=l}^{l+2^m-1} (x − c_j)`. Then `q_{lm} = x^{2^m} − ω^{rev(l/2^m)}`. -/
theorem lemma_7_2 {R : Type*} [CommRing R] (k : ℕ) (ω : R) (hω : IsPrincipalRoot ω (2 ^ k))
    (hn : IsUnit ((2 ^ k : ℕ) : R)) (m l : ℕ) (hm : m ≤ k) (hl : l < 2 ^ k) (hdvd : 2 ^ m ∣ l) :
    ∏ j ∈ Finset.Ico l (l + 2 ^ m), (X - C (ω ^ bitRev k j)) =
      X ^ (2 ^ m) - C (ω ^ bitRev k (l / 2 ^ m)) := by sorry

end AHU.FFT
