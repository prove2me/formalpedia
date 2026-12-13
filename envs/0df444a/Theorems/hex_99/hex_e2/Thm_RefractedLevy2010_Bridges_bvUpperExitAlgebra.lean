-- Prove2me | Theorems.hex_99.hex_e2.Thm_RefractedLevy2010_Bridges_bvUpperExitAlgebra
-- name    : RefractedLevy2010.Bridges.bvUpperExitAlgebra
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:46:10.206573+00:00
-- url     : https://prove2.me/theorems/99e2cf5f-7ed4-51ba-b81b-5453d0d6c24a
-- title:
--   Solve the two bounded-variation exit equations
-- statement:
--   Use the equation at the threshold to eliminate the unknown restart payoff and substitute it above and below.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

theorem RefractedLevy2010.Bridges.bvUpperExitAlgebra (p V W w : ℝ → ℝ) (b a : ℝ) (hba : b ≤ a)
    (hW : 0 < W b) (hV0 : 0 < V 0) (hVa : 0 < V (a-b)) (hWa : 0 < w a)
    (hbelow : ∀ x : ℝ, 0 ≤ x → x ≤ b → p x = W x / W b * p b ∧ w x = W x)
    (habove : ∀ x : ℝ, b ≤ x → x ≤ a →
      p x = V (x-b)/V (a-b) + (p b/W b)*(w x - V (x-b)/V (a-b)*w a))
    (hwb : w b = W b) (x : ℝ) (hx : 0 ≤ x) (hxa : x ≤ a) :
    p x = w x / w a  := by sorry
