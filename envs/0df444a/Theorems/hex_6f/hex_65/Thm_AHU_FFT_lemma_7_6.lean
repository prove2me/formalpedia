-- Prove2me | Theorems.hex_6f.hex_65.Thm_AHU_FFT_lemma_7_6
-- name    : AHU.FFT.lemma_7_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:50.684464+00:00
-- url     : https://prove2.me/theorems/6f65f775-cfe4-5054-9005-f9d5ac4ab185
-- title:
--   Lemma 7.6: a ≡ Σ a_i (−1)^i modulo ω^p + 1
-- statement:
--   Let $\omega$ be an integer, $p\ge0$ an integer, $m=\omega^p+1$, and let $a=\sum_{i=0}^{l-1}a_i\omega^{pi}$ where $0\le a_i<\omega^p$ for each $i$. Then $a\equiv\sum_{i=0}^{l-1}a_i(-1)^i$ modulo $m$.
--
--   Differences from the source:
--   - reading: ω and p unspecified in the lemma ('m = ω^p + 1 for some integer p', p. 266) → ω : ℤ, p : ℕ; reason: the §7.3 footnote (p. 265) says that from §7.3 on ω is an integer and arithmetic is modulo m; p is an exponent, so a nonnegative integer
--   - encoding: digits a_0, …, a_{l−1} → a : ℕ → ℤ, of which only a_0, …, a_{l−1} are used and constrained; reason: Lean convention; same sums
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 7.6, p. 266

import Mathlib

namespace AHU.FFT

/-- **Lemma 7.6** (Aho–Hopcroft–Ullman 1974, p. 266). Let `m = ω^p + 1` (`ω` an integer, §7.3
footnote) and let `a = ∑_{i=0}^{l-1} a_i ω^{pi}`, where `0 ≤ a_i < ω^p` for each `i`. Then
`a ≡ ∑_{i=0}^{l-1} a_i (−1)^i` modulo `m`. -/
theorem lemma_7_6 (ω : ℤ) (p l : ℕ) (a : ℕ → ℤ) (ha : ∀ i < l, 0 ≤ a i ∧ a i < ω ^ p) :
    (∑ i ∈ Finset.range l, a i * ω ^ (p * i)) ≡
      ∑ i ∈ Finset.range l, a i * (-1) ^ i [ZMOD ω ^ p + 1] := by sorry

end AHU.FFT
