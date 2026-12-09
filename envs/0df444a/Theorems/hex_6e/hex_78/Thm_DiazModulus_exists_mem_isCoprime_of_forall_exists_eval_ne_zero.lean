-- Prove2me | Theorems.hex_6e.hex_78.Thm_DiazModulus_exists_mem_isCoprime_of_forall_exists_eval_ne_zero
-- name    : DiazModulus.exists_mem_isCoprime_of_forall_exists_eval_ne_zero
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:23:46.897759+00:00
-- url     : https://prove2.me/theorems/6e78b3f3-f6fd-5024-8fbb-0cc5ff6f85c5
-- title:
--   Over an algebraically closed field, a space of polynomials with no common zero contains an element coprime to any given nonzero w
-- statement:
--   Let $k$ be an algebraically closed field, $F \subseteq k[X]$ a $k$-subspace such that for every $x \in k$ some $f \in F$ has $f(x) \ne 0$, and $w \in k[X]$ nonzero. Then some $f_0 \in F$ is coprime to $w$.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), Step 3 (the choice of f₀ ∈ F prime to w). Standard. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Step 3: a base-point-free `F` contains `f₀` prime to `w`. -/
theorem exists_mem_isCoprime_of_forall_exists_eval_ne_zero {k : Type*} [Field k] [IsAlgClosed k] (F : Submodule k k[X])
    (hb : ∀ x : k, ∃ f ∈ F, f.eval x ≠ 0) (w : k[X]) (hw : w ≠ 0) :
    ∃ f₀ ∈ F, IsCoprime f₀ w := by
  sorry

end DiazModulus
