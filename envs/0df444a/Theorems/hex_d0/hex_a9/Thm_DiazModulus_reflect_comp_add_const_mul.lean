-- Prove2me | Theorems.hex_d0.hex_a9.Thm_DiazModulus_reflect_comp_add_const_mul
-- name    : DiazModulus.reflect_comp_add_const_mul
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:25:01.515278+00:00
-- url     : https://prove2.me/theorems/d0a92faa-ff7d-5471-8f6c-893feb3f3da3
-- title:
--   T_{a+b}(fg) = T_a f · T_b g for deg f ≤ a and deg g ≤ b, where T_a f is the reversal in degree a of f(X + t)
-- statement:
--   For $t \in k$ and $a \ge 0$, $T_a f$ is the reversal in degree $a$ of $f(X + t)$; for $\deg f \le a$ it is $X^a f(t + 1/X)$. Let $k$ be a field, $t \in k$, $a, b \ge 0$ and $f, g \in k[X]$ with $\deg f \le a$ and $\deg g \le b$. Then $T_{a+b}(fg) = T_a f \cdot T_b g$.
-- source:
--   Standard (multiplicativity of the reversal, after a translation). Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- `T_{a+b}(fg) = T_a f · T_b g` for `T_a f = X^a f(t + 1/X)`, `deg f ≤ a`, `deg g ≤ b`. -/
theorem reflect_comp_add_const_mul {k : Type*} [Field k] (t : k) (a b : ℕ) (f g : k[X]) (hf : f.natDegree ≤ a)
    (hg : g.natDegree ≤ b) :
    Polynomial.reflect (a + b) ((f * g).comp (X + C t)) =
      Polynomial.reflect a (f.comp (X + C t)) * Polynomial.reflect b (g.comp (X + C t)) := by
  sorry

end DiazModulus
