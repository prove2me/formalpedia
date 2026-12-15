-- Prove2me | Theorems.hex_78.hex_ce.Thm_R36Paper_Prove2Me_remainder_edges_le_six
-- name    : R36Paper.Prove2Me.remainder_edges_le_six
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-15T12:45:45.657924+00:00
-- url     : https://prove2.me/theorems/78cecc9b-9c7a-5df2-8af7-28994f067a9f
-- title:
--   X2 — The seven-point remainder has at most six red edges
-- statement:
--   Let L be a seven-element set and p,q,r,e natural-number-valued functions, with p and q positive and p+q+r+e=5 pointwise. Let E be a natural number. Suppose the sum of singleton counts is at most eight, the sum of e is three, and the sum of r is 2E. Then E is at most six. Here p and q are attachments to the two blocks, r the internal degree, and e the root-neighbour contribution.
-- source:
--   Wang Mite, Two Short Proofs of the Upper Bound R(3,6) ≤ 18, v1.1, https://hexagonmath.org/2612.02300v1, §4.2, X2, final bound, PDF p. 5–6 (https://mandolin.github.io/mandolin-maths-base/ramsey/r36/papers/r36-two-short-proofs-v1.1-en.pdf#page=5).

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Definitions.hex_97.hex_a9.Def_R36Paper_Prove2Me_singletonCount

open Finset
open scoped BigOperators

namespace R36Paper.Prove2Me

theorem remainder_edges_le_six {W : Type*} (L : Finset W)
    (hL : L.card = 7) (p q r e : W → ℕ) (E : ℕ)
    (hp : ∀ s ∈ L, 1 ≤ p s) (hq : ∀ s ∈ L, 1 ≤ q s)
    (hbudget : ∀ s ∈ L, p s + q s + r s + e s = 5)
    (hcapacity : ∑ s ∈ L, singletonCount (p s) (q s) ≤ 8)
    (hroot : ∑ s ∈ L, e s = 3)
    (hhandshake : ∑ s ∈ L, r s = 2 * E) : E ≤ 6 := by
  sorry

end R36Paper.Prove2Me
