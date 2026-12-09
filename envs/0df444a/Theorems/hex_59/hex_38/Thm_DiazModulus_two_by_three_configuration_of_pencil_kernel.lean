-- Prove2me | Theorems.hex_59.hex_38.Thm_DiazModulus_two_by_three_configuration_of_pencil_kernel
-- name    : DiazModulus.two_by_three_configuration_of_pencil_kernel
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:25:29.434763+00:00
-- url     : https://prove2.me/theorems/5938b11f-db5a-5348-b9f6-71afdcd49e3e
-- title:
--   Two independent polynomials a, b and a space Z of dimension ≥ 3 with aZ, bZ ⊆ F give a 2 × 3 configuration in F
-- statement:
--   A *configuration* in a subspace $F \subseteq k[X]$ consists of linearly independent $x_1, x_2 \in k[X]$ and linearly independent $y_1, y_2, y_3 \in k[X]$ with $x_i y_j \in F$ for all $i, j$. Let $k$ be a field, $F \subseteq k[X]$ a subspace, $a, b \in k[X]$ linearly independent, and $Z \subseteq k[X]$ a subspace of dimension at least $3$ with $az \in F$ and $bz \in F$ for every $z \in Z$. Then $F$ has a configuration.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), §1 (τ(F) ≥ 3 gives a configuration). Standard. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- A pencil `(a, b)` of linearly independent polynomials and a space `Z` of dimension `≥ 3` with
`aZ, bZ ⊆ F` give a configuration in `F`. -/
theorem two_by_three_configuration_of_pencil_kernel {k : Type*} [Field k] (F : Submodule k k[X]) (a b : k[X])
    (hab : LinearIndependent k ![a, b]) (Z : Submodule k k[X]) (hZ : 3 ≤ Module.finrank k Z)
    (hZF : ∀ z ∈ Z, a * z ∈ F ∧ b * z ∈ F) :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F := by
  sorry

end DiazModulus
