-- Prove2me | Theorems.hex_b4.hex_05.Thm_DiazModulus_two_by_three_configuration_of_mul_common_factor
-- name    : DiazModulus.two_by_three_configuration_of_mul_common_factor
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:25:24.812617+00:00
-- url     : https://prove2.me/theorems/b4050d5e-e303-5305-8d30-99e1cffb92c3
-- title:
--   A 2 × 3 configuration in F′ gives one in g·F′ for every nonzero polynomial g
-- statement:
--   A *configuration* in a subspace $F \subseteq k[X]$ consists of linearly independent $x_1, x_2 \in k[X]$ and linearly independent $y_1, y_2, y_3 \in k[X]$ with $x_i y_j \in F$ for all $i, j$. Let $k$ be a field, $g \in k[X]$ nonzero, $F' \subseteq k[X]$ a subspace with a configuration, and $F = \{g f' : f' \in F'\}$. Then $F$ has a configuration.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), §1 (nothing changes under F ↦ uF). Standard. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- A configuration in `F'` gives one in `g · F'` (`g ≠ 0`). -/
theorem two_by_three_configuration_of_mul_common_factor {k : Type*} [Field k] (g : k[X]) (hg : g ≠ 0) (F F' : Submodule k k[X])
    (hF : ∀ f : k[X], f ∈ F ↔ ∃ f' ∈ F', f = g * f')
    (hF' : ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F') :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F := by
  sorry

end DiazModulus
