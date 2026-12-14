-- Prove2me | Theorems.hex_cd.hex_11.Thm_ChanTomoPT_lemma_7_5
-- name    : ChanTomoPT.lemma_7_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:38:52.508192+00:00
-- url     : https://prove2.me/theorems/cd1184e8-7d4c-5371-a537-44d9e2a1ff03
-- title:
--   Lemma 7.5 — r orthogonal Kraus operators with tr(K_i†K_i) ≤ 2d1/r
-- statement:
--   Let $d_1,d_2,r$ be integers with $d_1/d_2\le r\le d_1d_2$. There are $K_1,\dots,K_r:\mathbb C^{d_1}\to\mathbb C^{d_2}$ with $\operatorname{tr}(K_i^\dagger K_j)=0$ for $i\ne j$, $\operatorname{tr}(K_i^\dagger K_i)\le2d_1/r$, and $\sum_iK_i^\dagger K_i=I$.
--
--   Differences from the source:
--   - encoding: H_B a Hilbert space of dimension d2 → 0 < d2; reason: excludes the undefined division d1/d2 at d2 = 0
--   - encoding: tr(K_i†K_i) ≤ 2d1/r → real part of the trace; reason: the trace is real
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 7.5, p. 68

import Mathlib

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 7.5** (arXiv:2604.17369v2, Lemma 7.5, p. 68). Let `d1, d2, r` be integers with
`d1/d2 ≤ r ≤ d1 d2`, `H_A ≅ ℂ^{d1}`, `H_B ≅ ℂ^{d2}`. There are linear operators
`{K_i}_{i=1}^r`, `K_i : H_A → H_B`, with `tr(K_i† K_j) = 0` for `i ≠ j`,
`tr(K_i† K_i) ≤ 2 d1 / r` for every `i`, and `∑_i K_i† K_i = I_A`.

`H_B` is a Hilbert space of dimension `d2 ≥ 1`. `tr(K_i† K_i)` is real; its real part is
compared. -/
theorem lemma_7_5 (d1 d2 r : ℕ) (hd2 : 0 < d2) (h1 : (d1 : ℝ) / d2 ≤ r) (h2 : r ≤ d1 * d2) :
    ∃ K : Fin r → Matrix (Fin d2) (Fin d1) ℂ,
      (∀ i j, i ≠ j → Matrix.trace ((K i)ᴴ * K j) = 0) ∧
      (∀ i, (Matrix.trace ((K i)ᴴ * K i)).re ≤ 2 * (d1 : ℝ) / r) ∧
      ∑ i, (K i)ᴴ * K i = 1 := by sorry

end ChanTomoPT
