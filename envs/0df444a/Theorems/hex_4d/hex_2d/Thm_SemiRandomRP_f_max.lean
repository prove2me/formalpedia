-- Prove2me | Theorems.hex_4d.hex_2d.Thm_SemiRandomRP_f_max
-- name    : SemiRandomRP.f_max
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:14.103152+00:00
-- url     : https://prove2.me/theorems/4d2de2b2-0ab2-5890-becd-d6b23e3b05e5
-- title:
--   Maximum of f (corrected: y_a read as y^a) — f(x,y) ≤ f(1,1) = 2 on [0,2]²
-- statement:
--   Let $0<\delta\le1/2$ and $a=1/(2(1-\delta))$. The function
--   $$f(x,y)=(1-\delta)\,[x^a y^a+(2-x)^a(2-y)^a]+\delta\,[x^a(2-y)^a+(2-x)^a y^a]$$
--   attains its maximum on $0\le x,y\le2$ at $x=y=1$, the maximum value being $2$: $f(1,1)=2$ and $f(x,y)\le2$ for all $x,y\in[0,2]$.
--
--   Differences from the source:
--   - correction: 'x^a y_a' in the displayed definition of f → x^a y^a; reason: typewriter typo: the display just above (the bound on E(μ_s(A,B)) after the substitution, same page) has x^a y^a, and a subscript a has no meaning; no case is excluded
--   - reading: 'attains its maximum at x = y = 1 … the maximum value being 2' → f 1 1 = 2 ∧ ∀ x y ∈ [0,2], f x y ≤ 2; reason: this is what the proof uses; uniqueness of the maximizer is not claimed (at δ = 1/2, a = 1 and f ≡ 2)
--   - encoding: real powers μ^e, x^a → Real.rpow, with 0^e = 0 for e > 0; reason: the intended value at μ = 0 or x = 0; all bases are nonnegative
-- source:
--   Cornell TR 88-959, proof of Lemma 3 (Maximum of f), p. 9 (PDF 11)

import Mathlib

namespace SemiRandomRP

/-- Cornell TR 88-959, Section 4, p. 9 (PDF 11) ("Maximum of f"): for `0 < δ ≤ 1/2` and
`a = 1/(2(1-δ))`, the function
`f(x,y) = (1-δ)[x^a y^a + (2-x)^a (2-y)^a] + δ[x^a (2-y)^a + (2-x)^a y^a]`
attains its maximum on `0 ≤ x, y ≤ 2` at `x = y = 1`, the maximum value being `2`. -/
theorem f_max (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    let a : ℝ := 1 / (2 * (1 - δ))
    let f : ℝ → ℝ → ℝ := fun x y =>
      (1 - δ) * (x ^ a * y ^ a + (2 - x) ^ a * (2 - y) ^ a) +
        δ * (x ^ a * (2 - y) ^ a + (2 - x) ^ a * y ^ a)
    f 1 1 = 2 ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ 2 → 0 ≤ y → y ≤ 2 → f x y ≤ 2 := by sorry
