-- Prove2me | Theorems.hex_92.hex_6e.Thm_MeloHernandez2026_prop_sum_LCD
-- name    : MeloHernandez2026.prop_sum_LCD
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T10:36:50.555654+00:00
-- url     : https://prove2.me/theorems/926e9b37-f319-5a80-b163-343d1c08405f
-- title:
--   Propositions 3 and 6 (abstract form): for pairwise orthogonal self-adjoint idempotents e_i, every code sum_(j in J) A e_j is LCD
-- statement:
--   In an involutive inner product algebra, if e_i (i in a finite index set) are idempotents with e_i* = e_i and e_i e_j = 0 for i != j, then for every subset J the left ideal {sum_(j in J) y_j e_j} is LCD.
-- source:
--   F. D. de Melo-Hernández, C. A. Hernández-Melo and J. A. Dias de Mattos, On orthogonal complement ideals in involutive inner product algebras and applications to LCD group codes, arXiv:2612.26599 (2026), Propositions 3 and 6

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

namespace MeloHernandez2026

open MonoidAlgebra

theorem prop_sum_LCD {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (s : A → A)
    (B : LinearMap.BilinForm R A) (hB : IsIIPA s B) {ι : Type*} [Fintype ι] (e : ι → A)
    (hidem : ∀ i, e i * e i = e i) (hsa : ∀ i, s (e i) = e i)
    (horth : ∀ i j, i ≠ j → e i * e j = 0) (J : Finset ι) :
    IsDirectSum {x : A | ∃ y : ι → A, x = ∑ j ∈ J, y j * e j}
      (perp B {x : A | ∃ y : ι → A, x = ∑ j ∈ J, y j * e j}) := by
  sorry

end MeloHernandez2026
