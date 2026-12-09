-- Prove2me | Theorems.hex_57.hex_e4.Thm_DiazModulus_finrank_sq_reflect_comp_add_const_image_eq
-- name    : DiazModulus.finrank_sq_reflect_comp_add_const_image_eq
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:24:39.494133+00:00
-- url     : https://prove2.me/theorems/57e42ede-eb1e-56a4-b75b-4ff6d738c9b8
-- title:
--   The change of variable T_m preserves the dimension of the square: dim (T_m F)² = dim F² for F ⊆ P_m
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. For $t \in k$ and $a \ge 0$, $T_a f$ is the reversal in degree $a$ of $f(X + t)$; for $\deg f \le a$ it is $X^a f(t + 1/X)$. $F^2$ is the span of the products $fg$ with $f, g \in F$. Let $k$ be a field, $m \ge 0$, $t \in k$, $F \subseteq P_m$ a subspace and $F' = \{T_m f : f \in F\}$. Then $\dim F'^2 = \dim F^2$.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), §1 (nothing changes under a projective change of the variable). Standard. Proved from DiazModulus.reflect_comp_add_const_mul. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- `dim (T_m F)² = dim F²` (indeed `(T_m F)² = T_{2m}(F²)`). -/
theorem finrank_sq_reflect_comp_add_const_image_eq {k : Type*} [Field k] (m : ℕ) (t : k) (F F' : Submodule k k[X])
    (hF : F ≤ degreeLT k (m + 1)) (hF' : ∀ g : k[X], g ∈ F' ↔ ∃ f ∈ F, g = Polynomial.reflect m (f.comp (X + C t))) :
    Module.finrank k ↥(F' * F') = Module.finrank k ↥(F * F) := by
  sorry

end DiazModulus
