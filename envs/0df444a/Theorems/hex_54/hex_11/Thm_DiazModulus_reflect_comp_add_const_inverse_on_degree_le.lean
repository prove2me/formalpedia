-- Prove2me | Theorems.hex_54.hex_11.Thm_DiazModulus_reflect_comp_add_const_inverse_on_degree_le
-- name    : DiazModulus.reflect_comp_add_const_inverse_on_degree_le
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:24:58.289665+00:00
-- url     : https://prove2.me/theorems/5411369c-6e43-59e6-8b9d-2351f5734f50
-- title:
--   T_a f = reversal in degree a of f(X + t) and S_a g = (reversal in degree a of g)(X − t) are inverse bijections of P_a
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. Let $k$ be a field, $t \in k$ and $a \ge 0$. For $f \in P_a$ let $T_a f$ be the reversal in degree $a$ of $f(X + t)$, and for $g \in P_a$ let $S_a g$ be the reversal in degree $a$ of $g$, evaluated at $X - t$. Then $T_a f, S_a g \in P_a$, $S_a(T_a f) = f$ and $T_a(S_a g) = g$.
-- source:
--   Standard; the inverse of the change of variable of Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), §1. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- `T_a` and `S_a g = (reflect a g)(X − t)` are inverse bijections of `P_a`. -/
theorem reflect_comp_add_const_inverse_on_degree_le {k : Type*} [Field k] (t : k) (a : ℕ) :
    (∀ f : k[X], f.natDegree ≤ a →
      (Polynomial.reflect a (f.comp (X + C t))).natDegree ≤ a ∧
      (Polynomial.reflect a (Polynomial.reflect a (f.comp (X + C t)))).comp (X - C t) = f) ∧
    (∀ g : k[X], g.natDegree ≤ a →
      ((Polynomial.reflect a g).comp (X - C t)).natDegree ≤ a ∧
      Polynomial.reflect a (((Polynomial.reflect a g).comp (X - C t)).comp (X + C t)) = g) := by
  sorry

end DiazModulus
