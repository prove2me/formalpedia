-- Prove2me | Theorems.hex_93.hex_6e.Thm_DiazModulus_finrank_reflect_comp_add_const_image_eq
-- name    : DiazModulus.finrank_reflect_comp_add_const_image_eq
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:24:30.983706+00:00
-- url     : https://prove2.me/theorems/936ed4ad-dd21-57e2-983a-241d9f758f3b
-- title:
--   The change of variable T_m f = X^m f(t + 1/X) maps a subspace F ⊆ P_m onto a subspace of P_m of the same dimension
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. For $t \in k$ and $a \ge 0$, $T_a f$ is the reversal in degree $a$ of $f(X + t)$; for $\deg f \le a$ it is $X^a f(t + 1/X)$. Let $k$ be a field, $m \ge 0$, $t \in k$, $F \subseteq P_m$ a subspace and $F' = \{T_m f : f \in F\}$. Then $F' \subseteq P_m$ and $\dim F' = \dim F$.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), §1: the projective changes of the variable are replaced by the explicit map T_m. Standard. Proved from DiazModulus.reflect_comp_add_const_inverse_on_degree_le. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- `F' = T_m F` lies in `P_m` and has the dimension of `F`. -/
theorem finrank_reflect_comp_add_const_image_eq {k : Type*} [Field k] (m : ℕ) (t : k) (F F' : Submodule k k[X])
    (hF : F ≤ degreeLT k (m + 1)) (hF' : ∀ g : k[X], g ∈ F' ↔ ∃ f ∈ F, g = Polynomial.reflect m (f.comp (X + C t))) :
    F' ≤ degreeLT k (m + 1) ∧ Module.finrank k F' = Module.finrank k F := by
  sorry

end DiazModulus
