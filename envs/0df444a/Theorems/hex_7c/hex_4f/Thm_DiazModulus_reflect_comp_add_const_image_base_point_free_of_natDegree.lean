-- Prove2me | Theorems.hex_7c.hex_4f.Thm_DiazModulus_reflect_comp_add_const_image_base_point_free_of_natDegree
-- name    : DiazModulus.reflect_comp_add_const_image_base_point_free_of_natDegree
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:24:52.566934+00:00
-- url     : https://prove2.me/theorems/7c4f74de-4de3-58e4-8fc7-f17c856ac531
-- title:
--   The change of variable T_m preserves degree m: if F ⊆ P_m has no common zero and an element of degree m, so has T_m F
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. For $t \in k$ and $a \ge 0$, $T_a f$ is the reversal in degree $a$ of $f(X + t)$; for $\deg f \le a$ it is $X^a f(t + 1/X)$. Let $k$ be a field, $m \ge 0$, $t \in k$, $F \subseteq P_m$ a subspace and $F' = \{T_m f : f \in F\}$. Suppose that for every $x \in k$ some $f \in F$ has $f(x) \ne 0$, and that some $f \in F$ has degree exactly $m$. Then the same two properties hold for $F'$.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), §1 (degree m is preserved by projective changes of the variable). Standard. Proved from DiazModulus.reflect_comp_add_const_inverse_on_degree_le. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- `T_m` preserves "degree `m`" (no common zero in `k`, an element of exact degree `m`). -/
theorem reflect_comp_add_const_image_base_point_free_of_natDegree {k : Type*} [Field k] (m : ℕ) (t : k) (F F' : Submodule k k[X])
    (hF : F ≤ degreeLT k (m + 1)) (hF' : ∀ g : k[X], g ∈ F' ↔ ∃ f ∈ F, g = Polynomial.reflect m (f.comp (X + C t)))
    (hb : ((∀ x : k, ∃ f ∈ F, f.eval x ≠ 0) ∧ ∃ f ∈ F, f.natDegree = m)) :
    ((∀ x : k, ∃ f ∈ F', f.eval x ≠ 0) ∧ ∃ f ∈ F', f.natDegree = m) := by
  sorry

end DiazModulus
