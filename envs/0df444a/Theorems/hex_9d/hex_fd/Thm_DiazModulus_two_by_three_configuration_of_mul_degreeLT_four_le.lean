-- Prove2me | Theorems.hex_9d.hex_fd.Thm_DiazModulus_two_by_three_configuration_of_mul_degreeLT_four_le
-- name    : DiazModulus.two_by_three_configuration_of_mul_degreeLT_four_le
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:25:26.882757+00:00
-- url     : https://prove2.me/theorems/9dfd7d4b-f9b1-5115-8cad-bb704de1def8
-- title:
--   If w·P₃ ⊆ F for some w ≠ 0, then F has a 2 × 3 configuration: span(1, X) times span(w, wX, wX²)
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. A *configuration* in a subspace $F \subseteq k[X]$ consists of linearly independent $x_1, x_2 \in k[X]$ and linearly independent $y_1, y_2, y_3 \in k[X]$ with $x_i y_j \in F$ for all $i, j$. Let $k$ be a field, $F \subseteq k[X]$ a subspace and $w \ne 0$ with $wz \in F$ for every $z \in P_3$. Then $F$ has a configuration.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), Step 5 (w·P₃ = span(1, X)·wP₂ is a configuration). Proved from DiazModulus.two_by_three_configuration_of_pencil_kernel. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Step 5, first case: `w·P₃ ⊆ F` is a configuration (`X = span(1, T)`, `Z = w·P₂`). -/
theorem two_by_three_configuration_of_mul_degreeLT_four_le {k : Type*} [Field k] (F : Submodule k k[X]) (w : k[X]) (hw : w ≠ 0)
    (h : ∀ z ∈ degreeLT k 4, w * z ∈ F) :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F := by
  sorry

end DiazModulus
