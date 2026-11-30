-- Prove2me | Theorems.hex_d0.hex_e7.Thm_Kyprianou_Ch06_Bridges_completedExtremaUniqueOfSeparatedGlobalSupremaV2
-- name    : Kyprianou.Ch06.Bridges.completedExtremaUniqueOfSeparatedGlobalSupremaV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:23:10.982651+00:00
-- url     : https://prove2.me/theorems/d0e74563-f1d6-5d3c-8360-33c87622d050
-- title:
--   Completed extrema uniqueness from separated global supremum exclusion
-- statement:
--   If two completed maximum epochs differ, choose two strictly separating dense-grid endpoints. Each disjoint interval contains observations arbitrarily near the global supremum. Hence both interval suprema equal the global supremum, contrary to the separation hypothesis.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.completedExtremaUniqueOfSeparatedGlobalSupremaV2 (f : NNReal → Real) (e : NNReal)
    (d : Nat → NNReal)
    (hd : ∀ a b : NNReal, a < b → ∃ i : Nat, a < d i ∧ d i < b)
    (hb : BddAbove (f '' Icc 0 e))
    (hsep : ∀ i j : Nat, d i < d j → d j ≤ e →
      ¬ (sSup (f '' Icc 0 (d i)) = sSup (f '' Icc 0 e) ∧
        sSup (f '' Icc (d j) e) = sSup (f '' Icc 0 e))) :
    Set.Subsingleton {r : NNReal | r ≤ e ∧
      ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e ∧
        |(u : Real)-(r : Real)| < eps ∧ sSup (f '' Icc 0 e)-eps < f u} := by
  sorry
